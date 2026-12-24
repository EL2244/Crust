import MoulinHelped.Witness.Fast.ShortKeeper
import MoulinHelped.Witness.FastSigningOnBytes.Step
import MoulinHelped.Witness.FastSigningOnBytes.Wire
import MoulinHelped.Witness.SigningOnBytes.Phase
open MoulinHelped.Fast.Witness
noncomputable section
namespace MoulinHelped.ByteMove.Run.Sign
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinHelped.Approvals MoulinHelped.ByteMove.Run.Gate
open MoulinHelped.ByteMove.Run.Ideal (table)
open MoulinHelped.ByteMove.Run.OnBytes (Sup)
open MoulinHelped.Fast.Witness (shortRun afterW muOf)

variable {o : Oracles} {rid : Dig} (L : Low2 Below o (table rid)) (tab : Wit.Tab kit) (K : Bytes → Prop) (r₀ : Report) (msg ρ : Bytes) (M : MoulinMajority.Vals)
  {t : Task Tri} {own : Sit → OutputShares} (V : Bv o t own) (parts : List Bytes) (no base : ℕ) (past : List (Broadcast Tri)) (z₀ : GameState Tri)
def Briefed (d : Hosts Tri) (w : Wires Tri) (m : Below) (j : Sit) (n : ℕ) : Prop := (∃ τ ∈ d.traces[6 + j.val]?, Tr rid 100 parts false r₀ j (19 + n) τ) ∧
  (∃ l ∈ w.links[6 + j.val]?, BLink rid t M V.c₀ ρ j (base + j) n l ∧ l.last = V.B n j ∧ l.isOpen = decide (n ≠ 3)) ∧ BRun V no past (L.core m) j (base + j) n
def Short (n : ℕ) (D : Finset Sit) : Prop := ∃ d w m, Rch tab d (w, m) ∧ Lay K r₀ msg univ univ d ∧
  ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored ∧ (L.core m).2.reports = z₀.2.reports) ∧ ∀ j, Briefed L r₀ ρ M V parts no base past d w m j (lvl n D j)
variable {V L tab K r₀ msg ρ M parts no base past z₀} (sd : OnBytes.Sound tab L.toLow)
include sd
theorem short_all (k : Script.Kind t) (pk : ∀ e r m y, Sup o ((StepCall.move (.online (.peek e r))).answer (L.core m)) (y, L.core m) → L.act (.peek e r) m y m)
    (nx : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → l.fast = true → l.extra = 0 → l.task = t → l.digest = dgm rid 203 →
      Sup o ((StepCall.fastNext e r 0).answer (L.core m)) (y, z) → ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z)
    (hr : ∀ n, V.r n = sealedOf t M V.c₀ ρ V.B n)
    (kn : ∀ n < 3, K (viewIn rid (119 + n) (commonOf t (bf t n) (V.B n) fun _ => zeros 64)))
    (H : Short L tab K r₀ msg ρ M V parts no base past z₀ 0 ∅) : Short L tab K r₀ msg ρ M V parts no base past z₀ 3 ∅ := by
  refine all_rounds (N := 3) (fun n u D j hj ⟨d, w, m, r, y, c, q⟩ => ?_) (fun n _ ⟨d, w, m, r, y, c, q⟩ => ⟨d, w, m, r, y, c, fun j => lvl_next n j ▸ q j⟩) H 3 le_rfl
  obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, W, last, op⟩, R⟩ := q j
  rw [lvl_out hj] at T W last op R
  obtain ⟨x, l', m', mv, ⟨kp, ot, R'⟩, W', last', op'⟩ := brief_reply (L := L) (s := m) (B := V.B) (Q := fun z => BKeeps j (base + j) (L.core m) z ∧
      (∀ e' ≠ base + j, z.2.runs[e']? = (L.core m).2.runs[e']?) ∧ BRun V no past z j (base + j) (n + 1)) k u hl W (op.trans (by simp; omega)) last
      (fun r' s₁ cs => by
        by_cases c : n = 0 ∧ r' = heard t (bf t n) (V.B n) (fun _ => zeros 64) ρ none
        · obtain ⟨rfl, rfl⟩ := c
          obtain ⟨⟨x, hx, -⟩, wt, -⟩ := R
          exact ⟨_, pk _ _ s₁ _ (by rw [cs]; exact peek_at hx wt (V.first j _ x _ (by rw [hr]; rfl))), fun _ _ => rfl⟩
        · obtain ⟨y, u⟩ := peek_any (o := o) (L.core s₁) (base + j) r'
          exact ⟨y, pk _ _ s₁ y u, fun a b => (c ⟨a, b⟩).elim⟩)
      fun l' s₁ p a sh ex tk dg cs => by
    obtain ⟨z', sp, kp, ln, ot, R'⟩ := brief_next u R
    obtain ⟨m', a', cm⟩ := nx l' _ p s₁ _ _ z' a sh ex tk dg (cs ▸ sp)
    obtain ⟨x, hx, -, -, -, -, hd⟩ := R'.1
    exact ⟨m', hr n ▸ a', cm ▸ ⟨kp, ot, R'⟩, cm ▸ ln, cm ▸ kp.2.1, (V.f (n + 1) j).step, by simp [stepsOf, cm, Option.mem_def.1 hx, hd],
      by simpa using V.gv (n + 1) u j⟩
  have ns : ¬ τ.stores := by simp [Trace.stores, T.joins]
  have r' := gate_reply sd r hτ T.live (fun s => (ns s).elim) mv
  obtain ⟨T', ins⟩ := T.next (a := commonOf t (bf t n) (V.B n) fun _ => zeros 64) (b := privateOf t (bf t n) (V.B n) (fun _ _ => []) j)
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
      obtain ⟨⟨τ', a, b⟩, ⟨x, a', b'⟩, c'⟩ := q i
      rw [lvl_other e]
      exact ⟨⟨τ', (List.getElem?_set_ne (by omega)).trans a, b⟩, ⟨x, (List.getElem?_set_ne (by omega)).trans a', b'⟩,
        c'.frame kp (ot _ (by omega)) (by omega) e⟩
theorem brief_all {p : Sit → ReadyBatch} {D₀ : Transcript Tri} {w₀ m₀ d₀} {e cl : Sit → ℕ} (ht : D₀.task = t) (he : Injective e) (hb : base = z₀.2.runs.length)
    (op : ∀ (l : Link Tri) e ts msg m y z, l.task = t → l.digest = dgm rid 203 → Sup o ((StepCall.fastSign e ts msg 0).answer (L.core m)) (y, z) →
      ∃ m', L.act (.fastSign l e ts msg) m y m' ∧ L.core m' = z) (ks : ∀ j, j ∈ t.signers)
    (hq : ∀ j, V.f 0 j = sentW (p j).A [0] ((p j).on [0]) ∧ V.k 0 j = afterW t j (p j) [0] (muOf o (p j) msg))
    (hp : past = { request := ([0], msg), fast := true } :: D₀.past) (lm : msg.length < 2 ^ 100) (lρ : ρ.length = 64)
    (kp : ∀ j : Sit, (.ofNat 256 (Tri.point j) : Fin 256) ∈ (parts.getD 6 []).tail)
    (r : Rch tab d₀ (w₀, m₀)) (y : Lay K r₀ msg univ ∅ d₀) (c : L.core m₀ = z₀) (len : w₀.links.length = 6 ∧ d₀.traces.length = 6) (met : z₀.2.attemptsSpent = 0)
    (all : ∀ j, (∃ τ ∈ d₀.traces[cl j]?, Tr rid 100 parts false r₀ j 19 τ) ∧
      (∃ l ∈ w₀.links[cl j]?, l.party = j ∧ l.task = t ∧ l.n = 19 ∧ l.runBelow = .inr (e j) ∧ l.sid = ρ ∧ l.attempts = 0 ∧ l.owed = 0 ∧ l.masked = M) ∧
      ∃ a ∈ z₀.2.runs[e j]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = (no, own j) ∧ a.result = some (some (p j)) ∧ (p j).image 0 ≠ none) :
    Short L tab K r₀ msg ρ M V parts no base past z₀ 0 ∅ := by
  have step : ∀ n ≤ 3, ∃ d w m, Rch tab d (w, m) ∧ Lay K r₀ msg univ (univ.filter (·.val < n)) d ∧
      ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored ∧ (L.core m).2.reports = z₀.2.reports) ∧ (L.core m).2.attemptsSpent ≤ n ∧
      (L.core m).2.runs.length = base + n ∧ (∃ A, w.links = w₀.links ++ A ∧ A.length = n) ∧ (∃ A, d.traces = d₀.traces ++ A ∧ A.length = n) ∧
      ∀ j : Sit, if j.val < n then Briefed L r₀ ρ M V parts no base past d w m j 0 else (L.core m).2.runs[e j]? = z₀.2.runs[e j]? := by
    intro n u
    induction n with
    | zero => exact ⟨d₀, w₀, m₀, r, by simpa using y, by simp [c], by simp [c, met], by simp [c, hb], ⟨[], by simp⟩, ⟨[], by simp⟩, fun j => by simp [c]⟩
    | succ n ih =>
      obtain ⟨d, w, m, r, y, cs, mt, ln, ⟨A, hA, lA⟩, ⟨B, hB, lB⟩, q⟩ := ih (by omega)
      let j : Sit := ⟨n, u⟩
      obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, l1, l2, l3, l4, l5, l6, l7, l8⟩, a, ha, a1, a2, a3, a4, a5⟩ := all j
      have qj := q j
      rw [if_neg (lt_irrefl _)] at qj
      have at' : a.transcript.task = t := a2 ▸ ht
      have ds := bare_open (o := o) (w := (L.core m).1) (msg := msg) (qj.trans ha) a4 a5 (by show _ ≤ 32; omega) (at' ▸ a1 ▸ ks j)
      dsimp only at ds
      rw [at', a1, ← (hq j).1, ← (hq j).2, show a.own.2 = own j by rw [a3], ← V.body] at ds
      set s' := sentAt (Fast.Witness.opened o (L.core m).2 (e j) a (p j) [0] msg) (L.core m).2.runs.length (shortRun a [0] msg) (V.f 0 j) (V.k 0 j) with hs'
      have hl' : w.links[cl j]? = some l := by rw [hA, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]; exact hl
      have hτ' : d.traces[cl j]? = some τ := by rw [hB, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hτ).1]; exact hτ
      obtain ⟨x, l', m', mv, cm, W, last, opn⟩ := brief_opens (L := L) (s := m) (b := V.B 0 j) (z := ((L.core m).1, s')) (c₀ := V.c₀) hl' l4 (l5 ▸ lρ) lm l1 l2 l3 l6 l8 l7
        fun l' s₁ a b c => op l' _ _ _ s₁ _ _ a b (by rw [c]; exact ds)
      obtain ⟨d', r', y', t'⟩ := gate_wave sd r y hτ' T (small' _ _ (l5 ▸ lρ) lm) (kp j) mv
      have lw : w.links.length = 6 + n := by rw [hA, List.length_append, len.1, lA]
      have ld : d.traces.length = 6 + n := by rw [hB, List.length_append, len.2, lB]
      have b5 (i) (ne : i ≠ e j) (lt : i < (L.core m).2.runs.length) : s'.runs[i]? = (L.core m).2.runs[i]? := by
        simp only [hs', sentAt, Fast.Witness.opened]
        rw [List.getElem?_set_ne (by omega), List.getElem?_append_left (by simpa using lt), List.getElem?_set_ne ne.symm]
      refine ⟨d', _, m', r', by convert y' using 1; ext i; simp [j, Fin.ext_iff]; omega, by rw [cm]; exact cs,
        by rw [cm]; show _ + (if _ then _ else _) ≤ _; split_ifs <;> simp <;> omega, by rw [cm]; simp [hs', sentAt, Fast.Witness.opened, ln]; omega,
        ⟨A ++ [l'], by simp [hA], by simp [lA]⟩, ⟨B ++ [τ], by simp [t', hB], by simp [lB]⟩, fun i => ?_⟩
      have qi := q i
      have el (i) : e i < base := by obtain ⟨-, -, a, ha, -⟩ := all i; exact hb ▸ (List.getElem?_eq_some_iff.1 ha).1
      by_cases c₁ : i.val < n
      · rw [if_pos c₁] at qi; rw [if_pos (by omega)]
        obtain ⟨⟨τ', a, b⟩, ⟨x, a', b'⟩, c'⟩ := qi
        have ij : i ≠ j := fun v => by rw [v] at c₁; exact lt_irrefl _ c₁
        refine ⟨⟨τ', by rw [t', List.getElem?_append_left (by omega)]; exact a, b⟩, ⟨x, (List.getElem?_append_left (by omega)).trans a', b'⟩,
          c'.frame (j := j) (e := base + n) ?_ (by rw [cm]; exact b5 _ (by have := el j; omega) (by omega)) (by omega) ij⟩
        rw [cm]
        refine ⟨rfl, rfl, rfl, fun e' ne => ?_, fun i ne d => ?_⟩ <;> simp only [hs', sentAt, Fast.Witness.opened]
        · rw [List.lookup_cons, ln, beq_false_of_ne ne]
        · rw [List.lookup_cons, beq_false_of_ne (by simp [shortRun, a1, ne])]
      by_cases c₂ : i = j
      · subst c₂; rw [if_pos (by simp [j])]
        refine ⟨⟨τ, by rw [t', ← show d.traces.length = 6 + j.val from ld]; simp, T⟩,
          ⟨l', by rw [← show w.links.length = 6 + j.val from lw]; simp, l5 ▸ ln ▸ W, last, opn⟩, ?_⟩
        have dg : (shortRun a [0] msg).transcript = ⟨t, V.upto past 0⟩ := by simp only [shortRun, Bv.upto, hp, ← a2, at']
        have bd : V.B 0 j = { sum := (V.f 0 j).shown (((V.f 0 j).body (additiveShares a.transcript.task a.party a.own.2)).sum + 0) } := by rw [V.body, at', a1, a3]
        rw [cm, ← show (L.core m).2.runs.length = base + j.val from ln]
        refine ⟨⟨{ shortRun a [0] msg with log := [(V.f 0 j, _)] }, List.getElem?_set_self (by simp [Fast.Witness.opened]), a1, a3, dg,
          congrArg (· :: []) bd.symm, congrArg (fun y => some (V.f 0 j, y)) bd.symm⟩, List.lookup_cons_self, ?_⟩
        simp only [hs', sentAt, dg]
        simp only [shortRun, a1, a3]
        exact List.lookup_cons_self
      · rw [if_neg c₁] at qi; rw [if_neg fun v => c₂ (Fin.ext (by simp [j]; omega)), cm]
        exact (b5 _ (he.ne c₂) (by have := el i; omega)).trans qi
  obtain ⟨d, w, m, r, y, cs, -, -, -, -, q⟩ := step 3 le_rfl
  exact ⟨d, w, m, r, by convert y using 1; ext i; simp [show i.val < 3 from i.2], cs, fun j => (if_pos j.2).mp (q j)⟩
end MoulinHelped.ByteMove.Run.Sign
