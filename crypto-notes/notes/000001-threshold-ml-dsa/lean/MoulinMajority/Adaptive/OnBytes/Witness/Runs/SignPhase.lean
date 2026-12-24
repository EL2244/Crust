import MoulinMajority.Witness.SigningOnBytes.Phase
import MoulinMajority.Adaptive.OnBytes.Witness.Runs.SignRounds
/-! # The rounds of a signing session -/
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.ByteMove.Run.Sign.Falls
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.Approvals MoulinMajority.ByteMove.Run.Gate
open MoulinMajority.ByteMove.Run.Ideal (table)
open MoulinMajority.ByteMove.Run.OnBytes (Sup sup_eq does_of)
open MoulinMajority.Witness (waveQ muAt signing_start late_ask serve_spend)

variable {σ : Type} {o : Oracles} {rid : Dig} {L : Low2 σ o (table rid)} {tab : Wires Tri × σ → Prop} (sd : Shut tab L) {K : Bytes → Prop} {r₀ : Report}
  {d : Hosts Tri} {z z' : Wires Tri × σ} {j : Sit} {msg : Bytes}
theorem vouch_all (r : Rch tab d z) (y : Lay K r₀ msg ∅ ∅ d) : ∃ d', Rch tab d' z ∧ Lay K r₀ msg univ ∅ d' ∧ d'.traces = d.traces :=
  ⟨{ d with vouched := (List.finRange _).map (·, r₀), approved := (List.finRange _).map (·, r₀.name, msg) }, r,
    ⟨y.seen, y.disk, y.has, y.rosters, fun j _ => ⟨List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩, List.mem_map.2 ⟨j, List.mem_finRange j, rfl⟩⟩, by simp⟩, rfl⟩
include sd in
theorem gate_wave {O c τ x y} (r : Rch tab d z) (u : Lay K r₀ msg univ O d) (m : L.Makes (.sign c x) z (some y) z') :
    ∃ d', Rch tab d' z' ∧ Lay K r₀ msg univ (insert j O) d' ∧ d'.traces = d.traces ++ [τ] :=
  ⟨{ d with traces := d.traces ++ [τ], opened := (j, msg) :: d.opened }, sd.sign _ _ _ _ _ r m, ⟨u.seen, u.disk, u.has, u.rosters, u.vouched, fun i m => by
    rcases mem_insert.1 m with rfl | m
    exacts [List.mem_cons_self, List.mem_cons_of_mem _ (u.opened i m)]⟩, rfl⟩
/-- The session d on the message m is logged under the key number n, and party j has tagged it. -/
def Sgn {G : Setup} (n : ℕ) (d : Transcript G) (m : Bytes) (s : State G) (j : Party G) : Prop :=
  (∃ mu, (n, d, m, mu) ∈ s.sessions) ∧ ∃ τ ∈ s.tags, τ.1 = j ∧ τ.2.1 = d
theorem Sgn.mono {G : Setup} {n d m} {s s' : State G} {j} (u : Sgn n d m s j) (a : s.sessions ⊆ s'.sessions) (b : s.tags ⊆ s'.tags) : Sgn n d m s' j :=
  ⟨u.1.imp fun _ v => a v, u.2.imp fun _ v => ⟨b v.1, v.2⟩⟩
theorem does_open {G : Setup} {w : World G} {s : State G} {c a pool m f k} (hc : s.runs[c]? = some a) (hk : a.result = some (some pool))
    (hi : pool.image 0 ≠ none) (hm : s.attemptsSpent + 1 ≤ G.maxAttempts) (e : waveQ a.transcript.task a.party pool [0] m (muAt o pool m) = .send f k) :
    ∃ s', Does o (.online (.sign c [0] m)) (w, s) (.sent (f.body a.own.2)) (w, s') ∧ s'.stored = s.stored ∧ s'.reports = s.reports ∧ s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧
      s'.runs.length = s.runs.length + 1 ∧ (∀ c' ≠ c, c' < s.runs.length → s'.runs[c']? = s.runs[c']?) ∧ s'.runs[s.runs.length]? =
        some ⟨a.party, ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩, a.own, [(f, f.body a.own.2)], some k, none⟩ ∧
      s.sessions ⊆ s'.sessions ∧ s.tags ⊆ s'.tags ∧ (a.party ∈ a.transcript.task.parties →
        Sgn pool.key.keyNo ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩ m s' a.party) := by
  have hm' : s.attemptsSpent + (if a.transcript.task.IsLeader a.party then [0].length else 0) ≤ G.maxAttempts := by split_ifs <;> simp <;> omega
  obtain ⟨k₀, hq, he⟩ := signing_start a.transcript.task a.party pool [0] m
  have hf : k₀ (muAt o pool m) = .send f k := by unfold waveQ at e; rwa [hq] at e
  have fe : f.echo = a.transcript.task.parties := by
    obtain ⟨f', k', e', q, -⟩ := he (muAt o pool m); cases hf.symm.trans e'; exact q
  have lt := (List.getElem?_eq_some_iff.1 hc).1
  have : ∃ s', fixed o (State.answer realHooks (.sign c [0] m) s) = PMF.pure (.sent (f.body a.own.2), s') ∧ s'.stored = s.stored ∧ s'.reports = s.reports ∧
      s'.attemptsSpent ≤ s.attemptsSpent + 1 ∧ s'.runs.length = s.runs.length + 1 ∧ (∀ c' ≠ c, c' < s.runs.length → s'.runs[c']? = s.runs[c']?) ∧ s'.runs[s.runs.length]? =
        some ⟨a.party, ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩, a.own, [(f, f.body a.own.2)], some k, none⟩ ∧
      s.sessions ⊆ s'.sessions ∧ s.tags ⊆ s'.tags ∧ (a.party ∈ a.transcript.task.parties →
        Sgn pool.key.keyNo ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩ m s' a.party) := by
    simp only [State.answer, hc, hk]
    rw [if_pos ⟨by simp, by simp, by simpa using hi, hm'⟩, hq,
      late_ask o _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩, a.own, [], none, none⟩ (by simp), serve_spend, PMF.pure_bind]
    dsimp only
    rw [show Hop.eval o (digest hash (pool.key.pk pool.A) m) = muAt o pool m from rfl, hf,
      Witness.late_fly o _ s.runs.length ⟨a.party, ⟨a.transcript.task, { request := ([0], m) } :: a.transcript.past⟩, a.own, [], none, none⟩ (by simp)]
    refine ⟨_, rfl, rfl, rfl, by dsimp only; split_ifs <;> simp, by simp, fun i hi hil => ?_, by simp [Run.send], List.subset_cons_self .., by
      simp only [Run.send]; split_ifs; exacts [List.subset_cons_self .., fun _ => id], fun u => ⟨⟨_, List.mem_cons_self⟩, by
      simp only [Run.send, fe, if_pos u]; exact ⟨_, List.mem_cons_self, rfl, rfl⟩⟩⟩
    simp only [List.getElem?_set]
    rw [if_neg (by omega), List.getElem?_append_left (by simpa using hil), List.getElem?_set_ne (Ne.symm hi)]
  obtain ⟨s', a, b⟩ := this
  exact ⟨s', does_of (OnBytes.sup_map (fun r : Response G × State G => ((r.1, w), r.2)) (sup_eq a)), b⟩

variable {t : Task Tri} {own : Sit → OutputShares} {q₀} (V : Wv o t own q₀) (L tab K r₀ msg) (parts : List Bytes) (no base : ℕ) (past : List (Broadcast Tri)) (z₀ : GameState Tri) (kn : ℕ)
def Seated (d : Hosts Tri) (w : Wires Tri) (m : σ) (j : Sit) (n : ℕ) : Prop := (∃ τ ∈ d.traces[6 + j.val]?, Tr rid 100 parts false r₀ j (19 + n) τ) ∧
  (∃ l ∈ w.links[6 + j.val]?, WLink t j (base + j) n l ∧ l.last = V.B n j ∧ l.isOpen = decide (n ≠ 5)) ∧ WRun V no past (L.core m) j (base + j) n
def Phase (n : ℕ) (D : Finset Sit) : Prop := ∃ d w m, Rch tab d (w, m) ∧ Lay K r₀ msg univ univ d ∧
  ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored ∧ (L.core m).2.reports = z₀.2.reports ∧ ∀ j, Sgn kn ⟨t, past⟩ msg (L.core m).2 j) ∧ ∀ j, Seated L r₀ V parts no base past d w m j (lvl n D j)
variable {V L tab K r₀ msg parts no base past z₀ kn}
include sd
theorem phase_all (k : Script.Kind t) (nx : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → Sup o ((StepCall.next e r p).answer (L.core m)) (y, z) →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m')
    (kn' : ∀ n < 5, K (viewIn rid (119 + n) (commonOf t (wf t n) (V.B n) fun _ => zeros 64)))
    (H : Phase L tab K r₀ msg V parts no base past z₀ kn 0 ∅) : Phase L tab K r₀ msg V parts no base past z₀ kn 5 ∅ := by
  refine all_rounds (N := 5) (fun n u D j hj ⟨d, w, m, r, y, c, q⟩ => ?_) (fun n _ ⟨d, w, m, r, y, c, q⟩ => ⟨d, w, m, r, y, c, fun j => lvl_next n j ▸ q j⟩) H 5 le_rfl
  obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, W, last, op⟩, R⟩ := q j
  rw [lvl_out hj] at T W last op R
  obtain ⟨x, l', m', mv, ⟨kp, R'⟩, W', last', op', -⟩ := wave_reply (L := L) (s := m) (B := V.B) (Q := fun z => WKeeps (base + j) (L.core m) z ∧
      WRun V no past z j (base + j) (n + 1)) k u hl W (op.trans (by simp; omega)) last (fun _ => ⟨_, V.taken⟩) fun l' s₁ r a cs hr => by
    obtain ⟨z', sp, kp, R', st⟩ := wave_next u R hr
    obtain ⟨m', a', cm, -⟩ := nx l' r _ s₁ _ _ z' a (cs ▸ sp)
    exact ⟨m', a', cm ▸ ⟨kp, R'⟩, cm ▸ kp.2.2.2.2.2.1, cm ▸ kp.2.1, cm ▸ st⟩
  have ns : ¬ τ.stores := by simp [Trace.stores, T.joins]
  have r' := gate_reply sd (Wit.Pass.Held.replied o (table rid) d (6 + j.val) τ (commonOf t (wf t n) (V.B n) fun _ => zeros 64)
    (privateOf t (wf t n) (V.B n) (fun _ _ => []) j) (τ.stores ∧ ∃ y ∈ some x, 1 < y.length)) r (fun l₀ h₀ => by
      cases (Option.mem_def.1 h₀).symm.trans (Option.mem_def.1 hl)
      rw [W.task]; exact k.new) mv
  obtain ⟨T', ins⟩ := T.next (a := commonOf t (wf t n) (V.B n) fun _ => zeros 64) (b := privateOf t (wf t n) (V.B n) (fun _ _ => []) j)
    (fun e => by omega) nofun
  rw [Wit.Pass.Held.replied, if_neg (by simp [ns])] at r'
  refine ⟨_, _, m', r', ⟨fun x mx => (List.mem_append.1 mx).elim (fun mx => ?_) (y.seen x), y.disk, y.has, y.rosters, y.vouched, y.opened⟩,
    ⟨kp.1.trans c.1, kp.2.1.trans c.2.1, kp.2.2.1.trans c.2.2.1, fun i => (c.2.2.2 i).mono (kp.2.2.2.1 ▸ fun _ => id) kp.2.2.2.2.1⟩, fun i => ?_⟩
  · rcases ins x mx with rfl | ⟨e, -⟩
    exacts [by rw [← Nat.add_assoc]; exact kn' n u, by omega]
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
    (r : Rch tab d₀ (w₀, m₀)) (y : Lay K r₀ msg univ ∅ d₀) (c : L.core m₀ = z₀) (len : w₀.links.length = 6 ∧ d₀.traces.length = 6) (met : z₀.2.attemptsSpent = 0) (hkn : ∀ j, (p j).key.keyNo = kn)
    (all : ∀ j, (∃ τ ∈ d₀.traces[cl j]?, Tr rid 100 parts false r₀ j 19 τ) ∧ (∃ l ∈ w₀.links[cl j]?, l.party = j ∧ l.task = t ∧ l.n = 19 ∧ l.runBelow = .inr (e j) ∧ l.sid = ρ) ∧
      ∃ a ∈ z₀.2.runs[e j]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = (no, own j) ∧ a.result = some (some (p j)) ∧ (p j).image 0 ≠ none) :
    Phase L tab K r₀ msg V parts no base past z₀ kn 0 ∅ := by
  have step : ∀ n ≤ 3, ∃ d w m, Rch tab d (w, m) ∧ Lay K r₀ msg univ (univ.filter (·.val < n)) d ∧
      ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored ∧ (L.core m).2.reports = z₀.2.reports ∧
        ∀ j : Sit, j.val < n → Sgn kn ⟨t, past⟩ msg (L.core m).2 j) ∧ (L.core m).2.attemptsSpent ≤ n ∧
      (L.core m).2.runs.length = base + n ∧ (∃ A, w.links = w₀.links ++ A ∧ A.length = n) ∧ (∃ A, d.traces = d₀.traces ++ A ∧ A.length = n) ∧
      ∀ j : Sit, if j.val < n then Seated L r₀ V parts no base past d w m j 0 else (L.core m).2.runs[e j]? = z₀.2.runs[e j]? := by
    intro n u
    induction n with
    | zero => exact ⟨d₀, w₀, m₀, r, by simpa using y, by simp [c], by simp [c, met], by simp [c, hb], ⟨[], by simp⟩, ⟨[], by simp⟩, fun j => by simp [c]⟩
    | succ n ih =>
      obtain ⟨d, w, m, r, y, cs, mt, ln, ⟨A, hA, lA⟩, ⟨B, hB, lB⟩, q⟩ := ih (by omega)
      let j : Sit := ⟨n, u⟩
      obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, l1, l2, l3, l4, l5⟩, a, ha, a1, a2, a3, a4, a5⟩ := all j
      have qj := q j
      rw [if_neg (lt_irrefl _)] at qj
      obtain ⟨f, kf, e0, bd, -⟩ := V.flies 0 (by omega) j
      obtain ⟨s', ds, b1, b2, b3, b4, b5, b6, b8, b9, b10⟩ := does_open (o := o) (w := (L.core m).1) (m := msg) (qj.trans ha) a4 a5 (by show _ ≤ 32; omega)
        (by rw [a2, ht, a1, ← hq, ← V.first]; exact e0)
      have bd' : f.body a.own.2 = V.B 0 j := by rw [a3]; exact bd
      have hl' : w.links[cl j]? = some l := by rw [hA, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]; exact hl
      have hτ' : d.traces[cl j]? = some τ := by rw [hB, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hτ).1]; exact hτ
      obtain ⟨x, l', m', mv, cm, W, last, op⟩ := wave_opens (L := L) (s := m) k hl' l4 (l5 ▸ lρ) lm l1 l2 l3 ds
      obtain ⟨d', r', y', t'⟩ := gate_wave (j := j) (τ := τ) sd r y mv
      have lw : w.links.length = 6 + n := by rw [hA, List.length_append, len.1, lA]
      have ld : d.traces.length = 6 + n := by rw [hB, List.length_append, len.2, lB]
      refine ⟨d', _, m', r', by convert y' using 1; ext i; simp [j, Fin.ext_iff]; omega, by
          rw [cm]
          refine ⟨cs.1, b1.trans cs.2.1, b2.trans cs.2.2.1, fun i hi => ?_⟩
          by_cases c : i = j
          · have := b10 (by rw [a2, ht, k.old]; exact mem_univ _)
            rwa [hkn, a1, a2, ht, ← hp, ← c] at this
          · exact (cs.2.2.2 i (by have : i.val ≠ n := fun v => c (Fin.ext v); omega)).mono b8 b9,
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
  exact ⟨d, w, m, r, by convert y using 1; ext i; simp [show i.val < 3 from i.2], ⟨cs.1, cs.2.1, cs.2.2.1, fun j => cs.2.2.2 j j.2⟩, fun j => (if_pos j.2).mp (q j)⟩
end MoulinMajority.ByteMove.Run.Sign.Falls
