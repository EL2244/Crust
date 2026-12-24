import MoulinMajority.WithoutKeyFile.Witness.Ready
noncomputable section
namespace MoulinMajority.ByteMove.Run.Sign.NoKeyFile
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.Byte MoulinMajority.WithoutKeyFile.Approvals MoulinMajority.WithoutKeyFile.Approvals.Witness
open MoulinMajority.Approvals (hashOf Clash coeffs rhoIn hashOf_length)
open MoulinMajority.Witness MoulinMajority.Witness.More
open MoulinMajority.ByteMove.Run.Gate (Mk)
open MoulinMajority.Linking (passAt)
open MoulinMajority.ByteMove.Run.Ideal (table)
open MoulinMajority.ByteMove.Run.OnBytes (Sup)

section
variable {o : Oracles} {rid : Dig} {L : Low2 Below o (table rid)} {tab : Wit.Tab kit} (sd : OnBytes.Sound tab L.toLow) {K : Bytes → Prop} {r₀ : Report}
  {d : Hosts Tri} {z z' : Z} {j : Sit} {msg : Bytes}
variable (K r₀ msg) in
structure Lay (V O : Finset Sit) (d : Hosts Tri) : Prop where
  (seen : ∀ x ∈ d.seen, K x) (disk : ∀ e ∈ d.disk, e.2 = r₀) (has : ∀ j, (j, r₀) ∈ d.disk) (rosters : d.committees = [(0, r₀.committee)])
  (vouched : ∀ j ∈ V, (j, r₀.name, msg) ∈ d.approved) (opened : ∀ j ∈ O, (j, msg) ∈ d.opened)
include sd
theorem approve_all (r : Rch tab d z) (y : Lay K r₀ msg ∅ ∅ d) (rd : r₀.Reads) (hm : msg.take 1 ≠ [255])
    (k : K (keyIn o (table rid) r₀) ∧ K (imageIn o r₀)) (V : Finset Sit) :
    ∃ d', Rch tab d' z ∧ Lay K r₀ msg V ∅ d' ∧ d'.traces = d.traces := by
  induction V using Finset.induction_on with
  | empty => exact ⟨d, r, y, rfl⟩
  | insert j V _ ih =>
    obtain ⟨d₁, r₁, y₁, t₁⟩ := ih
    obtain ⟨_, d₂, z₂, t, rfl, rfl, v⟩ := can (o := o) (h := table rid) (M := Mv L) (d := d₁) (z := z) (p := (OperatorCall.approve j (r₀, blank) msg).answer kit)
      (Φ := fun a d₂ z₁ => a = some () ∧ z₁ = z ∧ Lay K r₀ msg (insert j V) ∅ d₂ ∧ d₂.traces = d₁.traces) fun v => by
        simp only [OperatorCall.answer, wq_bind, wq_need, own_iff (read_at y₁.disk (y₁.has j)) rfl rd, wq_modify] at v
        refine v.1 hm ⟨trivial, trivial, ⟨fun a m => ?_, y₁.disk, y₁.has, y₁.rosters, fun i m => ?_, by simp⟩, rfl⟩
        · simp only [Hosts.noted, List.cons_append, List.nil_append, List.mem_cons] at m
          rcases m with rfl | rfl | rfl | rfl | m; exacts [k.1, k.2, k.1, k.2, y₁.seen a m]
        · rcases mem_insert.1 m with rfl | m
          exacts [List.mem_cons_self, List.mem_cons_of_mem _ (y₁.vouched i m)]
    exact ⟨d₂, r₁.step sd (.inl (.approve j (r₀, blank) msg)) t rfl, v.1, v.2.trans t₁⟩
theorem gate_wave {O c τ a b y parts n cc} (r : Rch tab d z) (u : Lay K r₀ msg univ O d) (e : d.traces[c]? = some τ) (T : Tr rid cc parts false r₀ j n τ)
    (dc : decodeParts (encode [a, b, msg]) = some [a, b, msg]) (m : L.Makes (.sign c (encode [a, b, msg])) z (some y) z') :
    ∃ d', Rch tab d' z' ∧ Lay K r₀ msg univ (insert j O) d' ∧ d'.traces = d.traces ++ [τ] := by
  obtain ⟨_, d', _, t, rfl, rfl, v⟩ := can (p := WithoutKeyFile.Approvals.act kit (.sign c (encode [a, b, msg]))) (d := d) (z := z) (o := o) (h := table rid) (M := Mv L)
    (Φ := fun x d' z₁ => x = some y ∧ z₁ = z' ∧ Lay K r₀ msg univ (insert j O) d' ∧ d'.traces = d.traces ++ [τ]) fun v => by
      simp only [WithoutKeyFile.Approvals.act, wq_bind, wq_get, e, dc, wq_need, wq_set, wq_pass, wq_modify, wq_pure, id] at v
      refine v.1 ⟨T.live, by simp [T.joins], by rw [T.seat, T.name]; exact u.vouched j (mem_univ _)⟩ _ _ ⟨still_wave .., m⟩
        ⟨rfl, rfl, ⟨u.seen, u.disk, u.has, u.rosters, u.vouched, fun i m => ?_⟩, trivial⟩
      rcases mem_insert.1 m with rfl | m
      exacts [T.seat ▸ List.mem_cons_self, List.mem_cons_of_mem _ (u.opened i m)]
  exact ⟨d', r.step sd (.inr (.sign ..)) t, v⟩
omit sd
variable {t : Task Tri} {own : Sit → OutputShares} {q₀} (V : Wv o t own q₀) (L tab K r₀ msg) (parts : List Bytes) (no base : ℕ) (past : List (Broadcast Tri)) (z₀ : GameState Tri)
def Seated (d : Hosts Tri) (w : Wires Tri) (m : Below) (j : Sit) (n : ℕ) : Prop := (∃ τ ∈ d.traces[6 + j.val]?, Tr rid 100 parts false r₀ j (19 + n) τ) ∧
  (∃ l ∈ w.links[6 + j.val]?, WLink t j (base + j) n l ∧ l.last = V.B n j ∧ l.isOpen = decide (n ≠ 5)) ∧ WRun V no past (L.core m) j (base + j) n
def Phase (n : ℕ) (D : Finset Sit) : Prop := ∃ d w m, Rch tab d (w, m) ∧ Lay K r₀ msg univ univ d ∧
  ((L.core m).1 = z₀.1 ∧ (L.core m).2.stored = z₀.2.stored ∧ (L.core m).2.reports = z₀.2.reports) ∧ ∀ j, Seated L r₀ V parts no base past d w m j (lvl n D j)
variable {V L tab K r₀ msg parts no base past z₀}
include sd
theorem phase_all (k : Script.Kind t) (nx : ∀ (l : Link Tri) r p m e y z, l.runBelow = .inr e → Sup o ((StepCall.next e r p).answer (L.core m)) (y, z) →
      ∃ m', L.act (.step l r p) m y m' ∧ L.core m' = z ∧ L.Keeps 0 m m')
    (kn : ∀ n < 5, K (viewIn rid (119 + n) (commonOf t (wf t n) (V.B n) fun _ => zeros 64)))
    (H : Phase L tab K r₀ msg V parts no base past z₀ 0 ∅) : Phase L tab K r₀ msg V parts no base past z₀ 5 ∅ := by
  refine all_rounds (N := 5) (fun n u D j hj ⟨d, w, m, r, y, c, q⟩ => ?_) (fun n _ ⟨d, w, m, r, y, c, q⟩ => ⟨d, w, m, r, y, c, fun j => lvl_next n j ▸ q j⟩) H 5 le_rfl
  obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, W, last, op⟩, R⟩ := q j
  rw [lvl_out hj] at T W last op R
  obtain ⟨x, l', m', mv, ⟨kp, R'⟩, W', last', op', -⟩ := wave_reply (L := L) (s := m) (B := V.B) (Q := fun z => WKeeps (base + j) (L.core m) z ∧
      WRun V no past z j (base + j) (n + 1)) k u hl W (op.trans (by simp; omega)) last (fun _ => ⟨_, V.taken⟩) fun l' s₁ r a cs hr => by
    obtain ⟨z', sp, kp, R', st⟩ := wave_next u R hr
    obtain ⟨m', a', cm, -⟩ := nx l' r _ s₁ _ _ z' a (cs ▸ sp)
    exact ⟨m', a', cm ▸ ⟨kp, R'⟩, cm ▸ kp.2.2.2.2.2.1, cm ▸ kp.2.1, cm ▸ st⟩
  have ns : ¬ τ.writes := by simp [Trace.writes, T.joins]
  have r' := gate_reply sd r hτ T.live (fun s => (ns s).elim) mv
  obtain ⟨T', ins⟩ := T.next (a := commonOf t (wf t n) (V.B n) fun _ => zeros 64) (b := privateOf t (wf t n) (V.B n) (fun _ _ => []) j)
    (fun e => by omega) nofun
  rw [replied, if_neg (by simp [ns])] at r'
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
    (r : Rch tab d₀ (w₀, m₀)) (y : Lay K r₀ msg univ ∅ d₀) (c : L.core m₀ = z₀) (len : w₀.links.length = 6 ∧ d₀.traces.length = 6) (met : z₀.2.attemptsSpent = 0)
    (all : ∀ j, (∃ τ ∈ d₀.traces[cl j]?, Tr rid 100 parts false r₀ j 19 τ) ∧ (∃ l ∈ w₀.links[cl j]?, l.party = j ∧ l.task = t ∧ l.n = 19 ∧ l.runBelow = .inr (e j) ∧ l.sid = ρ) ∧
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
      obtain ⟨⟨τ, hτ, T⟩, ⟨l, hl, l1, l2, l3, l4, l5⟩, a, ha, a1, a2, a3, a4, a5⟩ := all j
      have qj := q j
      rw [if_neg (lt_irrefl _)] at qj
      obtain ⟨f, kf, e0, bd, -⟩ := V.flies 0 (by omega) j
      obtain ⟨s', ds, b1, b2, b3, b4, b5, b6⟩ := does_open (o := o) (w := (L.core m).1) (m := msg) (qj.trans ha) a4 a5 (by show _ ≤ 32; omega)
        (by rw [a2, ht, a1, ← hq, ← V.first]; exact e0)
      have bd' : f.body a.own.2 = V.B 0 j := by rw [a3]; exact bd
      have hl' : w.links[cl j]? = some l := by rw [hA, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hl).1]; exact hl
      have hτ' : d.traces[cl j]? = some τ := by rw [hB, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hτ).1]; exact hτ
      obtain ⟨x, l', m', mv, cm, W, last, op⟩ := wave_opens (L := L) (s := m) k hl' l4 (l5 ▸ lρ) lm l1 l2 l3 ds
      obtain ⟨d', r', y', t'⟩ := gate_wave sd r y hτ' T (small _ _ (l5 ▸ lρ) lm) mv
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
end

open Shared.Gauss
attribute [local irreducible] pickOffset least
theorem signs : WithoutKeyFile.Approvals.Witness.Signs := by
  obtain ⟨rid, tab, S, hg, L, T₁, T₂, rid₂, wd, κ, p, x, r₀, f₁, f₂, f₃, ν, parts, f, cl, pk, M, ht, hN, home, hT0, hκ, hfin, sto, bl, word, ⟨Ky, hK0, hKy⟩,
    hx, hx0, ⟨K, hK, hu0, hn0, h0, hj⟩, quiet, hq0, hp, og, rd, ρ₀, T₀, k2, k3, k4, d, w, m, r, ⟨-, b, A, inj, q⟩, g, rep⟩ := ready
  obtain ⟨S', rfl⟩ : ∃ S' : Sc, S = { S' with g := fineTable } := ⟨S, set_g hg⟩
  let S : Sc := { S' with g := fineTable }
  replace ht : S.t = tb S.key := ht
  replace hN : S.N = 2 := hN
  replace hκ : S.κ = fun _ => κ := hκ
  replace hfin : S.fin = fun j => some (p j) := hfin
  replace bl : S.before.length = 1 := bl
  replace word : (S.r 3).word = 0 := word
  replace q (j) := And.intro (show S.RunAt (L.core m) j 19 (A j) from (q j).1) (q j).2
  have kd : Script.Kind S.t := .inr ⟨_, home, ht⟩
  have pa : passAt S.t = 17 := by rw [ht]; rfl
  let msg : Bytes := []
  let D₀ : Transcript Tri := ⟨S.t, S.past 19⟩
  let own (j : Sit) : ℕ × OutputShares := (1, S.own j)
  let j₀ : Sit := ⟨0, by decide⟩
  have late (j) : ∃ e, A j = .inr e ∧ S.Passed (L.core m) j ∧ ∃ a ∈ (L.core m).2.runs[e]?, a.party = j ∧ a.transcript = D₀ ∧ a.own = own j ∧ a.result = some (some (p j)) := by
    have := (q j).1
    revert this; rcases A j with c | c <;> intro this
    · exact absurd this.1 (by rw [pa]; exact show ¬ 19 < 17 by decide)
    · obtain ⟨-, ps, -, -, a, b1, b2, b3, b4, -, b5⟩ := this
      exact ⟨c, rfl, ps, a, b1, b2, b3, b4.trans (congrArg (·, S.own j) bl), b5 (by rw [pa, hN]) _ (by rw [hfin]; rfl)⟩
  choose e he ps runs using late
  let K' (m : ℕ) : OutputShares := withKey (K m) (Ky m)
  have onc (j) : ∀ x ∈ read4, (own j).2 x = curve 1 (K' · x) (Tri.point j) := fun x hx => by
    simp only [read4, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    exacts [hK j _ (.inl rfl), hK j _ (.inr (.inl rfl)), hK j _ (.inr (.inr rfl)), (hKy j).1]
  have hold : D₀.task.parties = univ := kd.old
  have hf : D₀.task.f = 1 := kd.f
  have three : D₀.task.f + 1 ≤ #D₀.task.parties := by rw [hold, hf, Finset.card_fin]; simp [trio]
  have pin : Set.InjOn Tri.point D₀.task.parties := by rw [hold]; exact trio_point_inj
  have hgo : ∀ j, WaveGo fineTable own p D₀ [0] msg j := fun j => by
    refine wave_fits_fine D₀.task univ (fun j => (own j).2) p (fun j => muAt fineTable (p j) msg) msg (fun _ => rfl) (subset_univ _)
      pin (fun a _ => trio_point_le a) three (fun j => (hp j).2.1)
      (X := (K' · (.nonce 0))) (C := (K' · (.noise 0))) (fun j _ => by rw [hf]; exact onc j _ (by simp [read4]))
      (fun j _ => by rw [hf]; exact onc j _ (by simp [read4])) (fun j => (hp j).2.2.2 j₀)
      (fun j _ => by rw [hf]; exact lin_keep (lin_gvPoints ..) (gv_reads _ _) (onc j)) ?_ hj (waveQ₀ fineTable p D₀ [0] msg) (fun _ => rfl) j
    exact (gv_at _ _ _ hu0 hn0 hK0).trans h0
  obtain ⟨V⟩ := wave_values own p D₀ msg kd (fun j => (hp j).2.1) hq0 hgo
  let f₄ := chain rid 119 [] fun n => commonOf S.t (wf S.t n) (V.B n) fun _ => zeros 64
  let Kn (y : Bytes) : Prop := ((Tag rid 0 100 f₁ y ∨ Tag rid 200 204 f₃ y) ∨ Tag rid 100 120 f₂ y) ∨ Tag rid 120 125 f₄ y
  obtain ⟨d₁, r₁, y₁, t₁⟩ := approve_all (L := L) M.sound (K := Kn) (msg := msg) r ⟨fun x m => .inl (g.seen x m), fun e m => (g.disk e m).1, fun j => (g.full j nofun).1,
    g.rosters, by simp, by simp⟩ rd (by simp [msg]) ⟨.inl (.inl (.inr k2)), .inl (.inl (.inr k3))⟩ univ
  obtain ⟨d₂, w₂, m₂, r₂, y₂, ⟨c1, c2, c3⟩, q₂⟩ := phase_all (V := V) M.sound kd M.next (fun n u => .inr (tag_view (by omega) (by omega)))
    (open_all (L := L) (V := V) (parts := parts) (no := 1) (z₀ := L.core m) (e := e) (cl := cl) (ρ := ridOf ν (table rid) parts) M.sound kd rfl
      (fun i j u => inj (by rw [he, he, u])) rfl (fun _ => rfl) rfl (by simp [msg])
      (hashOf_length ..) r₁ y₁ rfl ⟨g.wire.2.2.1, t₁ ▸ g.wire.2.2.2⟩ b.met fun j => by
        obtain ⟨l, hl, W, a, -⟩ := (q j).2
        obtain ⟨a', u1, u2, u3, u4, u5⟩ := runs j
        exact ⟨t₁ ▸ g.traces j, ⟨l, hl, W.1, W.2.1, W.2.2.2.1, a.trans (he j), (W.2.2.2.2.2.2.2 (show 1 ≤ 19 by decide)).1⟩,
          a', u1, u2, u3, u4, u5, (hp j).2.2.1⟩)
  obtain ⟨c0, hc0⟩ := fit_zero_some Tri.point D₀.task.parties D₀.task.f
  have z0 : c0 0 = 0 := fit_zero_at _ _ pin (fun a _ => trio_point_le a) _ three (fun _ _ => rfl) hc0
  have zl (j) (_ : j ∈ D₀.task.parties) : zPoints (own j).2 = curve D₀.task.f (fun m => zPoints (K' m)) (Tri.point j) := by
    rw [hf]; exact lin_keep lin_zPoints z_reads (onc j)
  obtain ⟨cz, hcz⟩ := fit_of_curve zl
  have cz0 : cz 0 = zPoints (K' 0) := fit_unique pin (fun a _ => trio_point_le a) three hcz zl 0 (Nat.zero_le _)
  have nx0 (k) : (K' 0 (.nonce 0) k).2 = 0 := by
    have e := fit_unique pin (fun a _ => trio_point_le a) three (c' := fun m => ofQ fun k => (K' m (.nonce 0) k).2) hc0
      (fun j _ => funext fun k => Prod.ext (by rw [vals_curve_fst]; simp [ofQ]) (by
        have := congrArg (fun v => (v k).2) (onc j (.nonce 0) (by simp [read4]))
        rw [hf]; rw [vals_curve_snd] at this ⊢
        exact (hq0 j k).symm.trans this)) 0 (Nat.zero_le _)
    exact congrArg (fun v => (v k).2) (e.symm.trans z0)
  let v : Correct.Phase Tri := ⟨1, S.key, waveDg D₀ [0] msg, 0, κ.revealed, fun _ => 0, listOf S.t (wf S.t 4) (V.B 4), fun j => zPoints (own j).2, c0, V.cb, cz, 0⟩
  obtain ⟨pd, a, ma, adg, -, akept⟩ := ps j₀
  have arid : a.transcript.sid = some S.I := by rw [adg, pa]; exact S.past_rid 16
  have wd0 : (v.d.reply 4).word = 0 := by
    rw [← word, ← S.past_reply 19 3 (by decide)]
    simp only [v, waveDg, D₀, Transcript.reply, List.reverse_cons, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simp [S.past_length])]
  have img : v.image 0 0 = 0 := funext fun k => by
    simp only [Correct.Phase.image, wd0, show v.told 0 = some x from hx, Option.getD_some, rounded_zero _ hx0, Pi.zero_apply, Prod.snd_zero, zero_add]
    simp [Common.image, Chain.app_zero, modq]
  have H (pick) : v.Completed (L.core m₂) 0 pick a fun j => (own j).2 := ⟨⟨⟨by rw [adg]; exact (Task.after_plain kd.k).symm, _, _, ht⟩,
    ⟨j₀, c3 ▸ rep nofun j₀⟩, ⟨c1 ▸ ma, by rw [arid]; rfl, by rw [arid, c1, pd, List.map_append, List.getElem?_append_right (by simp [bl, v])]; simp [bl, v],
      κ, by rw [akept, hκ]; rfl, rfl⟩, by rw [show v.τ = 0 from rfl, img, Chain.app_zero]; exact (add_zero _).symm⟩,
    fun j _ => by
      obtain ⟨-, -, y, hy, y1, y2, y3, y4, y5, _, _, -, y6, -⟩ := q₂ j
      exact ⟨y, List.mem_of_getElem? hy, y1, y2, by rw [y6]; rfl, y3, y4, _, _, _, _, _, _, y5, V.values j⟩,
    ⟨hc0, V.taken.1, hcz⟩⟩
  have dig : v.digits 0 0 = some (enc' 14 0) := by
    show some (enc' 14 fun k => (c0 0 (1536 * 0 + k)).2 + v.image 0 0 k) = _
    rw [img, z0]; exact congrArg (some ∘ enc' 14) (funext fun k => add_zero _)
  have pk' : Correct.picksAt fineTable v 0 = some ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ := by
    simp only [Correct.picksAt, Ask.ans]
    rw [if_pos (by omega), show fineTable (.a v.key.rho) = (0 : Mat) from rfl, dig, Option.bind_some, Up.Table.pick]
    simp only [fine_h, Live.fine_ball, first_fine, Option.map_some]
  have tk : v.taken (Correct.picksAt fineTable v) = [0] := by
    have l : v.attempts.filter (Correct.picksAt fineTable v · ≠ none) = [0] := List.filter_cons_of_pos (by simp [pk'])
    rw [Correct.Phase.taken, l]; exact List.filter_cons_of_pos (by simpa using V.taken.2)
  have hh : Wit.hashAt kit tab = table rid := funext M.hash
  refine ⟨Tri, kit, tab, d₂, ((w₂, m₂.1), m₂.2), v, r₀, kit_ok', M.fair, r₂, hh ▸ clean y₂.seen, og, fun j _ => ?_, ?_⟩
  · obtain ⟨-, ⟨l, hl, W, last, op⟩, -⟩ := q₂ j
    refine ⟨⟨y₂.has j, by rw [y₂.rosters, Ideal.home_zero]; exact List.mem_singleton.2 rfl, (j, S.key, S.v j), ?_, rfl, rfl, ρ₀.symm, T₀.symm⟩,
      y₂.opened j (mem_univ _), l, List.mem_of_getElem? hl, W.seat, by rw [W.tries]; decide, by rw [W.n', W.start]; rfl,
      by rw [op]; simp [lvl], by rw [last]; exact (V.values j).2.2⟩
    show _ ∈ m₂.1.2.2.stored
    rw [← M.core, c2]; exact b.recs.2 sto j
  · show fixed _ (Correct.fails v _ _ m₂.1.2) = _
    rw [show Wit.signAt kit tab = fineTable from M.ora, ← M.core]
    have zz (k) : v.z (Correct.picksAt fineTable v) ⟨least v.d.task.row 0 (enc' 14 0) 0, take 48 Live.fineOut, Live.fineBall⟩ k =
        Correct.offset (least v.d.task.row 0 (enc' 14 0) 0) k := by
      show (cz 0 _).2 + Correct.offset _ k + 0 = _
      rw [cz0, z_at _ nx0 (show K' 0 .key = 0 from hK0), add_zero]; exact zero_add _
    suffices acc : _ from fails_of pk' dig (by rw [tk]; simp [v]) (H _) acc (not_not.2 ⟨trivial, Live.fine_weight,
      public_zero rfl (by rw [c1, adg]; exact b.quiet (by rw [pa]; decide) (by rw [ht]; nofun) ps quiet _) (fun k => by
        rw [Correct.Phase.x, show v.d.task = S.t from rfl, kd.old, kd.f, More.total_line fun j => onc j (.nonce 0) (by simp [read4])]; exact hn0 k),
      signs_zero (More.whole_zero _ hT0 hK0 fun j _ => by rw [c2, show v.key.committee = 0 from home, show Tri.f 0 = 1 from rfl, ← (hKy j).2]; exact b.recs.2 sto j) rfl (fun k => by
        rw [show v.d.task = S.t from rfl, kd.old, kd.f, More.total_line fun j => onc j (.nonce 0) (by simp [read4])]; exact nx0 k) zz⟩)
    exact accepted_fine _ hT0 _ _ _ zz
end MoulinMajority.ByteMove.Run.Sign.NoKeyFile
