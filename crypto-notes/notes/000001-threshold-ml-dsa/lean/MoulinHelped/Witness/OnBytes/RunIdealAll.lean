import MoulinHelped.Witness.OnBytes.MachKit
import MoulinHelped.Witness.OnBytes.RunIdealPhase
import MoulinHelped.Witness.OnBytes.RunIdealWave
import MoulinHelped.Witness.OnBytes.RunScriptAll
import MoulinHelped.Witness.OnBytes.RunWalkAll
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.Run.Ideal
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Approvals MoulinHelped.Byte
open MoulinHelped.Linking (passAt)

def pk₀ (j : Sit) : Bytes := .replicate 1568 (.ofNat 256 j)
theorem keys₀ : Keys pk₀ := ⟨fun i j e => by
  have := congrArg Fin.val ((List.replicate_inj.1 e).2.resolve_left (by norm_num)); have a : i.val < 3 := i.2; have b : j.val < 3 := j.2
  simp only [Fin.val_ofNat] at this; exact Fin.ext (by omega), fun _ => List.length_replicate⟩
variable {rid : Dig}
def inputs (R : Lap) (c : ℕ) (rest : Fin 256 → Bytes) (x : Fin 256) : Bytes :=
  if x.val = c then encode (label "rid" :: (R.parts ++ (univ.sort (· ≤ ·)).map R.ν))
  else if c < x.val ∧ x.val < c + 100 then encode [label "view", dgOf R.t R.ν R.B (table rid) R.parts (x.val - c - 1), R.common (x.val - c - 1)] else rest x
theorem known_lap {R : Lap} {c rest} (u : c ≤ 100) (e : code rid (encode (label "rid" :: (R.parts ++ (univ.sort (· ≤ ·)).map R.ν))) = .ofNat 256 c) :
    Known rid (inputs (rid := rid) R c rest) (encode (label "rid" :: (R.parts ++ (univ.sort (· ≤ ·)).map R.ν))) ∧
    ∀ n < 50, Known rid (inputs (rid := rid) R c rest) (encode [label "view", dgOf R.t R.ν R.B (table rid) R.parts n, R.common n]) := by
  refine ⟨by rw [Known, e, inputs, if_pos (by simp; omega)], fun n v => ?_⟩
  have : code rid (encode [label "view", dgOf R.t R.ν R.B (table rid) R.parts n, R.common n]) = ⟨c + n + 1, by omega⟩ := by
    rw [dg_mark (c := .ofNat 256 c) (by rw [ridOf, hashOf, table, e]), code_view]; ext; simp [Fin.val_add]; omega
  rw [Known, this, inputs, if_neg (by simp; omega), if_pos (by simp; omega)]
  simp [Nat.add_assoc]
theorem known_rest {R : Lap} {c rest x} (u : Known rid rest x) (v : (code rid x).val < c ∨ c + 100 ≤ (code rid x).val) :
    Known rid (inputs (rid := rid) R c rest) x := by rw [Known, inputs, if_neg (by omega), if_neg (by omega)]; exact u

theorem met : Wit.Met := by
  obtain ⟨g, T, B, rid, wd, key, v, K, lined⟩ := keyValues
  have home : key.committee = 0 := by obtain ⟨_, _, _, -, -, a, -⟩ := K; exact a
  obtain ⟨T', δ', B', K'⟩ := batchValues (flat g) key v home lined
  replace K := keyRun_flat K
  generalize ho : flat g = o at K K'
  obtain ⟨W1, W2, W3, W4⟩ := walks
  have ok : kit.Ok := kit_ok'
  let h := table rid; let data := rosterOf pk₀; let y := hashOf h "cohort" [data]
  obtain ⟨z₁, mv, ez, -⟩ := W1 _ o h (low o h) { pk := pk₀ } .init keys₀ rfl rfl
  obtain rfl : z₁ = .init := ez
  let w₁ : Wires Tri := { pk := pk₀, committees := [(0, data, y)] }
  obtain ⟨_, d₁, _, t₁, rfl, rfl, s₁, tr₁⟩ := Wit.Pass.can (p := Approvals.act kit (.committee 0 data)) (d := { pk := pk₀ }) (z := ({ pk := pk₀ }, .init)) (k := kit) (o := o) (h := h)
    (Φ := fun a d z => a = some [] ∧ z = (w₁, .init) ∧ Still (· = encode [label "cohort", data]) y [] d ∧ d.traces = []) fun u => by
      simp only [Approvals.act, wp_bind, wp_pass, wp_hashed, wp_modify, wp_pure, id] at u
      exact u _ _ mv ⟨rfl, rfl, ⟨by simp [Hosts.saw], rfl, rfl, rfl, rfl⟩, rfl⟩
  have r₁ := (Reach.first pk₀).step (x := .inr (.committee 0 data)) (z' := (d₁, w₁, .init)) t₁
  have three : Tri.threshold 0 ≤ #(univ : Finset Sit) := by rw [card_fin]; rfl
  have on0 : Tri.members 0 = univ := Witness.trio_on_zero
  obtain ⟨d₂, l, r₂, s₂, tr₂, fr, nw⟩ := start_all W2 (t := .keygen 0) (parts := keyTask y) (z := ⟨[], [], [], []⟩) (Q := Still (· = encode [label "cohort", data]) y [])
    (fun j d x b x' r q m => gate_key (data := data) rfl rfl r q m) r₁ s₁ (fun _ => ⟨keys₀, rfl, .inl ⟨rfl, rfl⟩⟩) (by simp [w₁]) (by simp)
    ⟨subset_rfl, ⟨⟨0, by decide⟩, show _ ∈ Tri.members 0 from on0 ▸ mem_univ _⟩, show Tri.threshold 0 ≤ #(Tri.members 0) from on0 ▸ three, trivial⟩ on0 on0 (fun _ => rfl) (by simp) rfl
  let ν (j : Sit) := (l j).nonce
  have cr : code rid (encode (label "rid" :: (keyTask y ++ (univ.sort (· ≤ ·)).map ν))) = .ofNat 256 0 := code_key_rid _
  obtain ⟨S, e1, e2, e3, e4, e5, e6, e7, e8, p0⟩ := key_script K
    (fun n => heard (.keygen 0) (at' (.keygen 0) n) (B n) ν (ridOf ν h (keyTask y)) (if n = 0 then some fun j : Sit => 0 + j.val else none)) (fun j => 0 + j.val) 3
    (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl (by funext n; simp only [heard, ridOf, hashOf, h, table, cr]; rw [show Fin.ofNat 256 0 = 0 from rfl, mark_zero, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn])
  let R := lapOf S ν (fun j i => ((l j).sent i).1) (keyTask y) fun j => w₁.links.length + j
  rw [← e1] at r₂
  have pa : passAt S.t + S.N = 31 := by rw [e1, e3]; rfl
  have t0 : S.t.attempts = 0 := by rw [e1]; rfl
  have F : R.Fit (low o h) := lap_fit S (fun n => by simp only [e6, Lap.got, lapOf, e1, e2, e7]) (.inl e1) (by rw [pa, e1]; decide)
    (fun j => (fr j).2.2.2.2.2.2.2.2.2.2.1) (fun i j e => by simpa [Fin.ext_iff] using e) fun t => (t t0).elim
  let r₀ : Report := ⟨y, dgOf R.t R.ν R.B h R.parts 31, key.rho, key.t, []⟩; let r₁ : Report := { r₀ with origin := zeros 64 }
  let rest (x : Fin 256) : Bytes := if x = 200 then encode [label "cohort", data] else if x = 201 then imageIn o r₀ else if x = 202 then keyIn o h r₀ else holdsIn r₁
  have k1 : Known rid rest (encode [label "cohort", data]) := by rw [Known, code_roster]; rfl
  have k2 : Known rid rest (keyIn o h r₀) := by rw [Known, keyIn, code_key]; rfl
  have k3 : Known rid rest (imageIn o r₀) := by rw [Known, imageIn, code_image]; rfl
  have k4 : Known rid rest (holdsIn r₁) := by rw [Known, holdsIn, code_holds]; rfl
  let inp := inputs (rid := rid) R 0 rest
  have i2 : Known rid inp (keyIn o h r₀) ∧ Known rid inp (imageIn o r₀) :=
    ⟨known_rest k2 (by rw [keyIn, code_key]; decide), known_rest k3 (by rw [imageIn, code_image]; decide)⟩
  obtain ⟨d₃, w₃, ⟨z₃, s₃⟩, r₃, ⟨⟨A₃, P₃, -⟩, -⟩, g₃⟩ := here_all (mk := true) (r₀ := r₀) (inp := inp) (pk := pk₀) (len := 3) F
    (fun n u D j hj => here_step ok W3 F (fun n => by simp only [R, lapOf, pa, t0]; simp) (fun _ => pa) (by simp [R, lapOf, e4, r₀]) (fun _ => rfl)
      (known_lap (by omega) cr).1 (fun n u => (known_lap (by omega) cr).2 n (by have : n < 31 := pa ▸ u; omega)) i2 u hj)
    ⟨d₂, _, _, r₂, lap_start (z := ⟨[], [], [], []⟩) (s := GameState.init.2) S p0 e7 e8 (e1 ▸ fr) nw (by simp) (by simp) (by simp) (by simp [GameState.init]) (fun _ u => (u t0).elim) rfl,
      fun x m => s₂.1 x m ▸ known_rest k1 (by rw [code_roster]; decide),
      fun j => ⟨_, by rw [tr₂, tr₁]; exact at_seat [] _ j, rfl, rfl, rfl, rfl, fun u => (u rfl).elim, rfl, rfl, rfl, rfl⟩, ⟨s₂.2.1, s₂.2.2.1, s₂.2.2.2.1⟩,
      by simp [s₂.2.2.2.2], fun j u => by simp [lvl] at u, by simp [w₁], rfl, rfl, by simp [w₁, seats_length], by simp [tr₂, tr₁, seats_length]⟩
  have full (j) := g₃.full j fun _ => pa
  have hold (j) : (j, key, v j) ∈ s₃.stored := e4 ▸ e5 ▸ P₃.holds j (.inr rfl)
  have recs : ∀ x ∈ s₃.stored, x.2.1 = key ∧ x.2.2 = v x.1 := e4 ▸ e5 ▸ P₃.recs
  have z3 : z₃.runs.length = 3 := P₃.count.1.trans e8
  let parts := batchTask y r₀.name (Approvals.keyOf o h key.rho key.t)
  have nl : r₀.name.length = 64 := hashOf_length ..
  obtain ⟨d₄, l', r₄, s₄, tr₄, fr', nw'⟩ := start_all W2 (t := .batch univ key 4) (parts := parts) (Q := Still (Known rid inp) y d₃.disk)
    (fun j d x b x' r q m => gate_batch (r₀ := r₀) rfl ⟨hashOf_length .., nl⟩ i2 r q (fun e m => (g₃.disk e m).1) (full j).1 m) r₃
    ⟨g₃.seen, g₃.quiet.1, g₃.quiet.2.1, g₃.quiet.2.2, rfl⟩ (fun j => ⟨g₃.wire.1 ▸ keys₀, g₃.wire.1 ▸ g₃.wire.2.1, .inr (by
      obtain ⟨x, m, e⟩ := (full j).2
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 ((List.find?_isSome (p := fun x : Sit × Bytes × KeyInfo × (Sit → ℕ) => decide (x.1 = j))).2 ⟨x, m, decide_eq_true e⟩)
      have hx' := List.find?_some hx
      obtain ⟨a, b⟩ := g₃.recs x (List.mem_of_find?_eq_some hx)
      exact ⟨r₀.name, key, x.2.2.2, nl, home, by rw [hx, ← of_decide_eq_true hx', ← a, ← e4, ← show _ = S.key from b], e4 ▸ g₃.recs, by rw [g₃.wire.1], rfl⟩)⟩)
    g₃.wire.2.2.1.le z3.le ⟨by show _ ⊆ Tri.members key.committee; rw [home, on0]; exact subset_univ _, ⟨⟨0, by decide⟩, mem_univ _⟩, ⟨by show 3 ≤ #(univ : Finset Sit); exact (card_fin 3).ge, by show #({1, 2, 3} : Finset ℕ) = 3; decide, by decide⟩,
      le_rfl, by decide, dvd_rfl, Or.inl ⟨rfl, rfl⟩⟩ rfl rfl (fun j => by
        simp only [State.share, Task.parties, mem_univ, if_true, Option.isSome_map, List.find?_isSome]; exact ⟨_, hold j, by simp⟩)
    (fun a m => by rw [((P₃.named a m).2.elim (·.trans e1) id :)]; simp [Task.cap]) rfl
  let ν' (j : Sit) := (l' j).nonce
  have cr' : code rid (encode (label "rid" :: (parts ++ (univ.sort (· ≤ ·)).map ν'))) = .ofNat 256 100 := code_batch_rid _
  obtain ⟨S', f1, f2, f3, f4, f5, f6, f7, f8, p0', fin⟩ := batch_script K' (fun n => heard (.batch univ key 4) (at' (.batch univ key 4) n) (B' n) ν' (ridOf ν' h parts)
    (if n = 0 then some fun j : Sit => z₃.runs.length + j.val else none)) (fun j => z₃.runs.length + j.val) (z₃.runs.length + 3) (fun _ => ⟨rfl, rfl, rfl, rfl, rfl⟩) rfl
  let R' := lapOf S' ν' (fun j i => ((l' j).sent i).1) parts fun j => w₃.links.length + j
  rw [← f1] at r₄
  have pa' : passAt S'.t + S'.N = 19 := by rw [f1, f3]; rfl
  have t4 : S'.t.attempts ≠ 0 := by rw [f1]; show 4 ≠ 0; decide
  have F' : R'.Fit (low o h) := lap_fit S' (fun n => by simp only [f6, Lap.got, lapOf, f1, f2, f7]) (.inr ⟨key, home, f1⟩) (by rw [pa', f1]; show 19 < 20 + 4; decide)
    (fun j => (fr' j).2.2.2.2.2.2.2.2.2.2.1) (fun i j e => by simpa [Fin.ext_iff] using e) fun _ => pa'
  let inp' := inputs (rid := rid) R' 100 inp
  have up {x} (u : Known rid inp x) : Known rid inp' x := known_rest u (by
    by_contra c; push Not at c
    rw [Known, show inp (code rid x) = holdsIn r₁ by
      simp only [inp, inputs, rest]; rw [if_neg (by omega), if_neg (by omega), if_neg, if_neg, if_neg] <;> (intro e; rw [e] at c; revert c; decide)] at u
    rw [u, holdsIn, code_holds] at c; revert c; decide)
  obtain ⟨d₅, w₅, ⟨z₅, s₅⟩, r₅, ⟨⟨A₅, P₅, L₅⟩, -⟩, g₅⟩ := here_all (mk := false) (r₀ := r₀) (inp := inp') (pk := pk₀) (len := 6) F'
    (fun n u D j hj => here_step ok W3 F' (fun n => by simp [R', lapOf, t4]) (by simp) (by simp [R', lapOf, f4, r₀]) (by simp)
      (known_lap le_rfl cr').1 (fun n u => (known_lap le_rfl cr').2 n (by have : n < 19 := pa' ▸ u; omega)) ⟨up i2.1, up i2.2⟩ u hj)
    ⟨d₄, _, _, r₄, lap_start S' p0' f7 f8 (f1 ▸ fr') nw' (fun a m => ⟨(P₃.named a m).1, (P₃.named a m).2.elim (·.trans e1) id⟩)
      (fun x m => have := (P₃.tables x m).elim (·.trans e1) id; ⟨by rw [this, f1]; simp, this⟩) (fun y m => ⟨(P₃.passed y m).1, t4⟩) (f4 ▸ f5 ▸ recs)
      (fun j _ => f4 ▸ f5 ▸ hold j) P₃.met, fun x m => up (s₄.1 x m),
      fun j => ⟨_, by rw [tr₄, show R'.c j = d₃.traces.length + j from congrArg (· + j.val) (g₃.wire.2.2.1.trans g₃.wire.2.2.2.symm)]; exact at_seat _ _ j, rfl, rfl, rfl, rfl, fun u => (u rfl).elim, rfl, rfl, rfl, rfl⟩,
      ⟨s₄.2.1, s₄.2.2.1, s₄.2.2.2.1⟩, fun e m => ⟨(g₃.disk e (s₄.2.2.2.2 ▸ m)).1, by simp⟩, fun j _ => ⟨s₄.2.2.2.2 ▸ (full j).1, (full j).2⟩,
      fun x m => (g₃.recs x m).imp_right (·.trans (e4.trans f4.symm)), g₃.wire.1, g₃.wire.2.1, by simp [g₃.wire.2.2.1, seats_length],
      by simp [tr₄, g₃.wire.2.2.2, seats_length]⟩
  have late (j) : ∃ e, A₅ j = .inr e ∧ ∃ a ∈ s₅.runs[e]?, a.party = j ∧ a.transcript = S'.dg 19 ∧ ∃ p, a.result = some (some p) ∧ p.key = key ∧ p.image 0 ≠ none := by
    have := P₅.runs j
    rw [show lvl R'.N ∅ j = 19 from pa'] at this
    revert this; rcases A₅ j with c | c <;> intro this
    · have := this.1; rw [f1] at this; exact absurd this (show ¬ 19 < 17 by decide)
    · obtain ⟨-, a, b1, b2, b3, -, b4⟩ := this; obtain ⟨p, c1, c2⟩ := fin j
      exact ⟨c, rfl, a, b1, b2, b3, p, b4 p (by rw [f1]; exact c1), c2⟩
  choose e he runs using late
  obtain ⟨y₀, hy⟩ : ∃ y₀, s₅.stored[0]? = some y₀ := by
    have := P₅.holds ⟨0, by decide⟩ (.inl t4); exact ⟨_, List.getElem?_eq_getElem (List.length_pos_of_mem this)⟩
  have yk : y₀.2.1 = key := (P₅.recs y₀ (List.mem_of_getElem? hy)).1.trans f4
  have ready (m : Bytes) (lm : m.length ≤ 65) : ∃ data z', Wit.Ready kit o h d₅ (w₅, z₅, s₅) (seats.map R'.c) r₀.name m 0 σ₀ data z' ∧ z'.2.2.stored = s₅.stored := by
    have lm' : m.length < 2 ^ 100 := lm.trans_lt (by norm_num)
    obtain ⟨z', op, rc, wv⟩ := opens (o := o) (h := h) W4 (w := w₅) (z := z₅) (rid := ridOf ν' h parts) (c := R'.c) (fun i j u => P₅.inj (by rw [he, he, u]))
      (hashOf_length ..) lm' (by rw [dg_t, f1]; rfl) P₅.met (fun j => let ⟨x, a, b, c, _⟩ := L₅ j
        ⟨x, a, c.trans (he j), (b.2.2.2.2.2.2.2.1 (by rw [show lvl R'.N ∅ j = 19 from pa']; omega)).1, b.2.2.2.2.1⟩) runs
    refine ⟨_, z', ⟨fun c u => ?_, ⟨_, _, _, decode_encode _ ?_⟩, op, y₀, rc ▸ hy, yk ▸ wv, ho ▸ verifies_flat g _ _ _⟩, rc⟩
    · obtain ⟨j, -, rfl⟩ := List.mem_map.1 u
      obtain ⟨τ, a, b, -, -, -, -, -, c, -, d⟩ := g₅.traces j
      exact ⟨τ, a, b, by simp [c], d⟩
    · have big (n : ℕ) (u : n ≤ 65) := lenBytes_lt (L := n) (u.trans_lt ((show 65 < 2 ^ 7 by norm_num).trans (Nat.pow_lt_pow_right (by norm_num) (by norm_num))))
      have := big 64 (by omega); have := big 2 (by omega); have := big 1 (by omega); have := big _ lm
      refine lt_of_le_of_lt (b := 2 ^ 11) ?_ (Nat.pow_lt_pow_right (by norm_num) (by norm_num))
      simp only [encode_cons, encode_nil, List.length_append, List.length_cons, List.length_reverse, le_length, ridOf, hashOf_length,
        show (counted [0]).length = 2 from rfl, show ([2] : Bytes).length = 1 from rfl, List.length_nil]; omega
  have k5 : Known rid inp' (holdsIn r₁) := up (known_rest k4 (by rw [holdsIn, code_holds]; decide))
  obtain ⟨data₁, z₁, a₁, -⟩ := ready [] (by simp); obtain ⟨data₂, z₂, a₂, rc₂⟩ := ready (holdsOf h r₁) (by simp [holdsOf, hashOf_length])
  refine ⟨Tri, kit, o, h, d₅, _, ⟨ok, r₅, clean g₅.seen⟩, ⟨_, _, _, _, _, _, _, a₁, by simp [g₅.quiet.1], by simp [g₅.quiet.2.1]⟩,
    _, r₁, _, _, _, _, a₂, fun x m u => ?_, ⟨hashOf_length .., nl, .inr List.length_replicate⟩,
    clean (inp := inp') fun x m => (List.mem_cons.1 m).elim (fun u => u ▸ k5) (g₅.seen x),
    fun x m => by rw [rc₂, hy] at m; cases m; rw [yk]; exact ⟨rfl, rfl⟩⟩
  have := congrArg (·.origin.length) ((g₅.disk x m).1.symm.trans u)
  simp [r₀, r₁, zeros] at this
end MoulinHelped.ByteMove.Run.Ideal
