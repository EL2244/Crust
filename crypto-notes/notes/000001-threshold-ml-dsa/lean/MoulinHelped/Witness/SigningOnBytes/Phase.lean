import MoulinHelped.Witness.SigningOnBytes.Rounds
import MoulinHelped.Witness.SigningOnBytes.WaveWire
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Approvals MoulinHelped.ByteMove.Run.Gate
open MoulinHelped.ByteMove.Run.Ideal (table)
open MoulinHelped.ByteMove.Run.OnBytes (Sup sup_eq does_of)
open MoulinHelped.Witness (waveQ muAt signing_start late_ask serve_spend)

variable {o : Oracles} {rid : Dig} {L : Low2 Below o (table rid)} {tab : Wit.Tab kit} (sd : OnBytes.Sound tab L.toLow) {K : Bytes → Prop} {r₀ : Report}
  {d : Hosts Tri} {z z' : Z} {j : Sit} {msg : Bytes}
variable (K r₀ msg) in
structure Lay (V O : Finset Sit) (d : Hosts Tri) : Prop where
  (seen : ∀ x ∈ d.seen, K x) (disk : ∀ e ∈ d.disk, e.2 = r₀) (has : ∀ j, (j, r₀) ∈ d.disk) (rosters : d.committees = [(0, r₀.committee)])
  (vouched : ∀ j ∈ V, (j, r₀) ∈ d.vouched ∧ (j, r₀.name, msg) ∈ d.approved) (opened : ∀ j ∈ O, (j, msg) ∈ d.opened)
include sd
theorem vouch_all (r : Rch tab d z) (y : Lay K r₀ (holdsOf (table rid) r₀) ∅ ∅ d) (rd : r₀.Reads)
    (k : K (keyIn o (table rid) r₀) ∧ K (imageIn o r₀) ∧ K (holdsIn r₀)) (V : Finset Sit) :
    ∃ d', Rch tab d' z ∧ Lay K r₀ (holdsOf (table rid) r₀) V ∅ d' ∧ d'.traces = d.traces := by
  induction V using Finset.induction_on with
  | empty => exact ⟨d, r, y, rfl⟩
  | insert j V _ ih =>
    obtain ⟨d₁, r₁, y₁, t₁⟩ := ih
    obtain ⟨_, d₂, z₂, t, rfl, rfl, v⟩ := can (o := o) (h := table rid) (M := Mv L) (d := d₁) (z := z) (p := (OperatorCall.vouch j r₀).answer kit)
      (Φ := fun a d₂ z₁ => a = some () ∧ z₁ = z ∧ Lay K r₀ (holdsOf (table rid) r₀) (insert j V) ∅ d₂ ∧ d₂.traces = d₁.traces) fun v => by
        simp only [OperatorCall.answer, wq_bind, own_iff (read_at y₁.disk (y₁.has j)) rfl rd, wq_holding, wq_modify] at v
        refine v ⟨trivial, trivial, ⟨fun a m => ?_, y₁.disk, y₁.has, y₁.rosters, fun i m => ?_, by simp⟩, rfl⟩
        · simp only [Hosts.saw, List.cons_append, List.nil_append, List.mem_cons] at m
          rcases m with rfl | rfl | rfl | rfl | rfl | m; exacts [k.2.2, k.1, k.2.1, k.1, k.2.1, y₁.seen a m]
        · rcases mem_insert.1 m with rfl | m
          exacts [⟨List.mem_cons_self, List.mem_cons_self⟩, ⟨List.mem_cons_of_mem _ (y₁.vouched i m).1, List.mem_cons_of_mem _ (y₁.vouched i m).2⟩]
    exact ⟨d₂, r₁.step sd (.inl (.vouch j r₀)) t, v.1, v.2.trans t₁⟩
theorem gate_wave {O c τ a b x y parts n cc} (r : Rch tab d z) (u : Lay K r₀ msg univ O d) (e : d.traces[c]? = some τ) (T : Tr rid cc parts false r₀ j n τ)
    (dc : decodeParts (encode [a, b, msg, x]) = some [a, b, msg, x]) (kp : (.ofNat 256 (Tri.point j) : Fin 256) ∈ (parts.getD 6 []).tail)
    (m : L.Makes (.sign c (encode [a, b, msg, x])) z (some y) z') :
    ∃ d', Rch tab d' z' ∧ Lay K r₀ msg univ (insert j O) d' ∧ d'.traces = d.traces ++ [τ] := by
  obtain ⟨_, d', _, t, rfl, rfl, v⟩ := can (p := Approvals.act kit (.sign c (encode [a, b, msg, x]))) (d := d) (z := z) (o := o) (h := table rid) (M := Mv L)
    (Φ := fun x' d' z₁ => x' = some y ∧ z₁ = z' ∧ Lay K r₀ msg univ (insert j O) d' ∧ d'.traces = d.traces ++ [τ]) fun v => by
      simp only [Approvals.act, wq_bind, wq_get, e, dc, T.seat, T.parts, kp, if_true, wq_need, wq_set, wq_pass, wq_modify, wq_pure, id] at v
      refine v.1 ⟨T.live, by simp [T.joins], fun _ => by rw [T.name]; exact (u.vouched j (mem_univ _)).2⟩ _ _ ⟨still_wave .., m⟩
        ⟨rfl, rfl, ⟨u.seen, u.disk, u.has, u.rosters, u.vouched, fun i m => ?_⟩, trivial⟩
      rcases mem_insert.1 m with rfl | m
      exacts [List.mem_cons_self, List.mem_cons_of_mem _ (u.opened i m)]
  exact ⟨d', r.step sd (.inr (.sign ..)) t, v⟩
theorem certifies {V O σ} (u : Lay K r₀ msg V O d) (rd : r₀.Reads) (v : Correct.Accepted o ⟨r₀.rho, o (.a r₀.rho), high r₀.t⟩ (holdsOf (table rid) r₀) σ) :
    Wit.Certifies kit tab d ((z.1, z.2.1), z.2.2) r₀ σ := fun j => by
  have ok : Takes' o (table rid) (r₀, σ) := by
    have e : PMF.pure (Verifies o ⟨r₀.rho, o (.a r₀.rho), high r₀.t⟩ (holdsOf (table rid) r₀) σ ∧ KeyOnly.weight σ.h ≤ 55) = PMF.pure True := v
    have := (PMF.mem_support_pure_iff (α := Prop) _ _).2 (rfl (a := Verifies o ⟨r₀.rho, o (.a r₀.rho), high r₀.t⟩ (holdsOf (table rid) r₀) σ ∧ KeyOnly.weight σ.h ≤ 55))
    rw [e] at this
    exact ⟨rd, (of_eq_true ((PMF.mem_support_pure_iff _ _).1 this)).1⟩
  obtain ⟨_, d', _, t, rfl, rfl⟩ := can (o := o) (h := table rid) (M := Mv L) (d := d) (z := z) (p := (OperatorCall.approve j (r₀, σ) []).answer kit)
    (Φ := fun a _ z₁ => a = some () ∧ z₁ = z) fun w => by
      have rd' : (d.saw [holdsIn r₀]).read kit j r₀.committee = some (j, r₀) := read_at (d := d) u.disk (u.has j)
      simp only [OperatorCall.answer, wq_bind, wq_certified, wq_need, own_iff rd' rfl rd, wq_modify] at w
      exact w.1 ⟨by simp, by simpa using ok⟩ ⟨trivial, trivial⟩
  exact ⟨[], d', path_real sd t⟩
omit sd
theorem does_open {G : Setup} {w : World G} {s : State G} {c a pool m f k} (hc : s.runs[c]? = some a) (hk : a.result = some (some pool))
    (hi : pool.image 0 ≠ none) (hm : s.attemptsSpent + 1 ≤ G.maxAttempts) (e : waveQ a.transcript.task a.party pool [0] m (muAt o pool m) = .send f k) :
    ∃ s', Does o (.online (.sign c [0] m)) (w, s) (.sent (f.body a.own.2)) (w, s') ∧ s'.stored = s.stored ∧ s'.reports = s.reports ∧ s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧
      s'.runs.length = s.runs.length + 1 ∧ (∀ c' ≠ c, c' < s.runs.length → s'.runs[c']? = s.runs[c']?) ∧ s'.runs[s.runs.length]? =
        some ⟨a.party, ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩, a.own, [(f, f.body a.own.2)], some k, none⟩ := by
  have hm' : s.attemptsSpent + (if a.transcript.task.IsSpender a.party then [0].length else 0) ≤ G.maxAttempts := by split_ifs <;> simp <;> omega
  obtain ⟨k₀, hq, -⟩ := signing_start a.transcript.task a.party pool [0] m
  have hf : k₀ (muAt o pool m) = .send f k := by unfold waveQ at e; rwa [hq] at e
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  have : ∃ s', fixed o (State.answer realHooks (.sign c [0] m) s) = PMF.pure (.sent (f.body a.own.2), s') ∧ s'.stored = s.stored ∧ s'.reports = s.reports ∧
      s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧ s'.runs.length = s.runs.length + 1 ∧ (∀ c' ≠ c, c' < s.runs.length → s'.runs[c']? = s.runs[c']?) ∧ s'.runs[s.runs.length]? =
        some ⟨a.party, ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩, a.own, [(f, f.body a.own.2)], some k, none⟩ := by
    simp only [State.answer, hc, hk]
    rw [if_pos ⟨by simp, by simp, by simpa using hi, hm'⟩, hq,
      late_ask o _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩, a.own, [], none, none⟩ (by simp), serve_spend, PMF.pure_bind]
    dsimp only
    rw [show Hop.eval o (digest hash (pool.key.pk pool.A) m) = muAt o pool m from rfl, hf,
      Witness.late_fly o _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩, a.own, [], none, none⟩ (by simp)]
    refine ⟨_, rfl, rfl, rfl, by dsimp only; split_ifs <;> simp, by simp, fun i hi hil => ?_, by simp [Run.send]⟩
    simp only [List.getElem?_set]
    rw [if_neg (by omega), List.getElem?_append_left (by simpa using hil), List.getElem?_set_ne (Ne.symm hi)]
  obtain ⟨s', a, b⟩ := this
  exact ⟨s', does_of (OnBytes.sup_map (fun r : Response G × State G => ((r.1, w), r.2)) (sup_eq a)), b⟩

variable {t : Task Tri} {own : Sit → OutputShares} {q₀} (V : Wv o t own q₀) (L tab K r₀ msg) (parts : List Bytes) (no base : ℕ) (past : List (Broadcast Tri)) (z₀ : GameState Tri)
def Seated (d : Hosts Tri) (w : Wires Tri) (m : Below) (j : Sit) (n : ℕ) : Prop := (∃ τ ∈ d.traces[6 + j.val]?, Tr rid 100 parts false r₀ j (19 + n) τ) ∧
  (∃ l ∈ w.links[6 + j.val]?, WLink t j (base + j) n l ∧ l.last = V.B n j ∧ l.isOpen = decide (n ≠ 5)) ∧ WRun V no past (L.core m) j (base + j) n
def Phase (n : ℕ) (D : Finset Sit) : Prop := ∃ d w m, Rch tab d (w, m) ∧ Lay K r₀ msg univ univ d ∧
  ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored ∧ (L.core m).2.reports = z₀.2.reports) ∧ ∀ j, Seated L r₀ V parts no base past d w m j (lvl n D j)
variable {V L tab K r₀ msg parts no base past z₀}
include sd
theorem phase_all (k : Script.Kind t) (nx : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = false → Sup o ((StepCall.next e r p).answer (L.core m)) (y, z) →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m')
    (kn : ∀ n < 5, K (viewIn rid (119 + n) (commonOf t (wf t n) (V.B n) fun _ => zeros 64)))
    (H : Phase L tab K r₀ msg V parts no base past z₀ 0 ∅) : Phase L tab K r₀ msg V parts no base past z₀ 5 ∅ := by
  refine all_rounds (N := 5) (fun n u D j hj ⟨d, w, m, r, y, c, q⟩ => ?_) (fun n _ ⟨d, w, m, r, y, c, q⟩ => ⟨d, w, m, r, y, c, fun j => lvl_next n j ▸ q j⟩) H 5 le_rfl
  obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, W, last, op⟩, R⟩ := q j
  rw [lvl_out hj] at T W last op R
  obtain ⟨x, l', m', mv, ⟨kp, R'⟩, W', last', op', -⟩ := wave_reply (L := L) (s := m) (B := V.B) (Q := fun z => WKeeps (base + j) (L.core m) z ∧
      WRun V no past z j (base + j) (n + 1)) k u hl W (op.trans (by simp; omega)) last (fun _ => ⟨_, V.taken⟩) fun l' s₁ r a sh cs hr => by
    obtain ⟨z', sp, kp, R', st⟩ := wave_next u R hr
    obtain ⟨m', a', cm, -⟩ := nx l' r _ s₁ _ _ z' a sh (cs ▸ sp)
    exact ⟨m', a', cm ▸ ⟨kp, R'⟩, cm ▸ kp.2.2.2.2.2.1, cm ▸ kp.2.1, cm ▸ st⟩
  have ns : ¬ τ.stores := by simp [Trace.stores, T.joins]
  have r' := gate_reply sd r hτ T.live (fun s => (ns s).elim) mv
  obtain ⟨T', ins⟩ := T.next (a := commonOf t (wf t n) (V.B n) fun _ => zeros 64) (b := privateOf t (wf t n) (V.B n) (fun _ _ => []) j)
    (fun e => by omega) nofun nofun
  rw [Wit.Pass.Held.replied, if_neg (by simp [ns])] at r'
  refine ⟨_, _, m', r', ⟨fun x mx => (List.mem_append.1 mx).elim (fun mx => ?_) (y.seen x), y.disk, y.has, y.rosters, y.vouched, y.opened⟩,
    ⟨kp.1.trans c.1, kp.2.1.trans c.2.1, kp.2.2.1.trans c.2.2⟩, fun i => ?_⟩
  · rcases ins x mx with rfl | ⟨e, -⟩
    exacts [by rw [← Nat.add_assoc]; exact kn n u, by omega]
  · by_cases e : i = j
    · subst e; rw [lvl_self]
      exact ⟨⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hτ).1, T'⟩, ⟨l', List.getElem?_set_self (List.getElem?_eq_some_iff.1 hl).1, W', last', op'⟩, R'⟩
    · have ne : j.val ≠ i.val := fun v => e (Fin.ext v.symm)
      obtain ⟨⟨τ', a, b⟩, ⟨x, a', b'⟩, x', c'⟩ := q i
      rw [lvl_other e]
      exact ⟨⟨τ', (List.getElem?_set_ne (by omega)).trans a, b⟩, ⟨x, (List.getElem?_set_ne (by omega)).trans a', b'⟩, x',
        (kp.2.2.2.2.2.2 _ (by omega)).trans c'.1, c'.2⟩
theorem open_all (k : Script.Kind t) {p : Sit → ReadyBatch} {D₀ : Transcript Tri} {w₀ m₀ d₀} {e cl : Sit → ℕ} {ρ : Bytes} (ht : D₀.task = t) (he : Injective e) (hb : base = z₀.2.runs.length)
    (hq : ∀ j, q₀ j = waveQ t j (p j) [0] msg (muAt o (p j) msg)) (hp : past = { request := ([0], msg) } :: D₀.past) (lm : msg.length < 2 ^ 100) (lρ : ρ.length = 64)
    (kp : ∀ j : Sit, (.ofNat 256 (Tri.point j) : Fin 256) ∈ (parts.getD 6 []).tail)
    (r : Rch tab d₀ (w₀, m₀)) (y : Lay K r₀ msg univ ∅ d₀) (c : L.core m₀ = z₀) (len : w₀.links.length = 6 ∧ d₀.traces.length = 6) (met : z₀.2.attemptsSpent = 0)
    (all : ∀ j, (∃ τ ∈ d₀.traces[cl j]?, Tr rid 100 parts false r₀ j 19 τ) ∧ (∃ l ∈ w₀.links[cl j]?, l.party = j ∧ l.task = t ∧ l.n = 19 ∧ l.runBelow = .inr (e j) ∧ l.sid = ρ ∧ l.attempts = 0) ∧
      ∃ a ∈ z₀.2.runs[e j]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = (no, own j) ∧ a.result = some (some (p j)) ∧ (p j).image 0 ≠ none) :
    Phase L tab K r₀ msg V parts no base past z₀ 0 ∅ := by
  have step : ∀ n ≤ 3, ∃ d w m, Rch tab d (w, m) ∧ Lay K r₀ msg univ (univ.filter (·.val < n)) d ∧
      ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored ∧ (L.core m).2.reports = z₀.2.reports) ∧ (L.core m).2.attemptsSpent ≤ n ∧
      (L.core m).2.runs.length = base + n ∧ (∃ A, w.links = w₀.links ++ A ∧ A.length = n) ∧ (∃ A, d.traces = d₀.traces ++ A ∧ A.length = n) ∧
      ∀ j : Sit, if j.val < n then Seated L r₀ V parts no base past d w m j 0 else (L.core m).2.runs[e j]? = z₀.2.runs[e j]? := by
    intro n u
    induction n with
    | zero => exact ⟨d₀, w₀, m₀, r, by simpa using y, by simp [c], by simp [c, met], by simp [c, hb], ⟨[], by simp⟩, ⟨[], by simp⟩, fun j => by simp [c]⟩
    | succ n ih =>
      obtain ⟨d, w, m, r, y, cs, mt, ln, ⟨A, hA, lA⟩, ⟨B, hB, lB⟩, q⟩ := ih (by omega)
      let j : Sit := ⟨n, u⟩
      obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, l1, l2, l3, l4, l5, l6⟩, a, ha, a1, a2, a3, a4, a5⟩ := all j
      have qj := q j
      rw [if_neg (lt_irrefl _)] at qj
      obtain ⟨f, kf, e0, bd, -⟩ := V.flies 0 (by omega) j
      obtain ⟨s', ds, b1, b2, b3, b4, b5, b6⟩ := does_open (o := o) (w := (L.core m).1) (m := msg) (qj.trans ha) a4 a5 (by show _ ≤ 32; omega)
        (by rw [a2, ht, a1, ← hq, ← V.first]; exact e0)
      have bd' : f.body a.own.2 = V.B 0 j := by rw [a3]; exact bd
      have hl' : w.links[cl j]? = some l := by rw [hA, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]; exact hl
      have hτ' : d.traces[cl j]? = some τ := by rw [hB, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hτ).1]; exact hτ
      obtain ⟨x, l', m', mv, cm, W, last, op⟩ := wave_opens (L := L) (s := m) k hl' l4 (l5 ▸ lρ) lm l1 l2 l3 l6 ds
      obtain ⟨d', r', y', t'⟩ := gate_wave sd r y hτ' T (small _ _ (l5 ▸ lρ) lm) (kp j) mv
      have lw : w.links.length = 6 + n := by rw [hA, List.length_append, len.1, lA]
      have ld : d.traces.length = 6 + n := by rw [hB, List.length_append, len.2, lB]
      refine ⟨d', _, m', r', by convert y' using 1; ext i; simp [j, Fin.ext_iff]; omega, by rw [cm]; exact ⟨cs.1, b1.trans cs.2.1, b2.trans cs.2.2⟩,
        by rw [cm]; exact b3.trans (by omega), by rw [cm, b4, ln]; rfl, ⟨A ++ [l'], by simp [hA], by simp [lA]⟩, ⟨B ++ [τ], by simp [t', hB], by simp [lB]⟩, fun i => ?_⟩
      have qi := q i
      have el (i) : e i < base := by obtain ⟨-, -, a, ha, -⟩ := all i; exact hb ▸ (List.getElem?_eq_some_iff.1 ha).1
      by_cases c₁ : i.val < n
      · rw [if_pos c₁] at qi; rw [if_pos (by omega)]
        obtain ⟨⟨τ', a, b⟩, ⟨x, a', b'⟩, x', c'⟩ := qi
        exact ⟨⟨τ', by rw [t', List.getElem?_append_left (by omega)]; exact a, b⟩, ⟨x, (List.getElem?_append_left (by omega)).trans a', b'⟩, x',
          by rw [cm]; exact (b5 _ (by have := el j; omega) (by omega)).trans c'.1, c'.2⟩
      by_cases c₂ : i = j
      · subst c₂; rw [if_pos (by simp [j])]
        have b7 := b6; rw [ln, show s' = (L.core m').2 by rw [cm]] at b7
        refine ⟨⟨τ, by rw [t', ← show d.traces.length = 6 + j.val from ld]; simp, T⟩,
          ⟨l', by rw [← show w.links.length = 6 + j.val from lw]; simp, ln ▸ W, last.trans bd', op⟩, _, b7, a1, a3, a2 ▸ ht, by rw [hp, a2]; rfl,
          congrArg (· :: []) bd', f, kf, e0, rfl, congrArg (fun y => some (f, y)) bd'⟩
      · rw [if_neg c₁] at qi; rw [if_neg fun v => c₂ (Fin.ext (by simp [j]; omega)), cm]
        exact (b5 _ (he.ne c₂) (by have := el i; omega)).trans qi
  obtain ⟨d, w, m, r, y, cs, -, -, -, -, q⟩ := step 3 le_rfl
  exact ⟨d, w, m, r, by convert y using 1; ext i; simp [show i.val < 3 from i.2], cs, fun j => (if_pos j.2).mp (q j)⟩
end MoulinHelped.ByteMove.Run.Sign
