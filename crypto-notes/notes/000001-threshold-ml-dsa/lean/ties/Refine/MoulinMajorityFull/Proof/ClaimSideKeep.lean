import Refine.MoulinMajorityFull.Proof.ClaimSide
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Function Shared.Games Moulin.Proof Common
variable {G : Setup} {s s' : St G} {h : Party G} {p : Proc G} {x : Public} {z : Shown}

theorem readTask_side {d : Bytes} {y : TaskOf} (e : readTask d = some y) : ∃ q, decodeParts d = some q ∧
    y.committee = q.getD 3 [] ∧ y.keyShare = q.getD 5 [] ∧ (y.kind = 1 ∨ y.kind = 2 ∨ y.kind = 3 ∨ y.kind = 4) := by
  unfold readTask at e
  obtain ⟨q, hq, e⟩ := Option.bind_eq_some_iff.1 e
  refine ⟨q, hq, ?_⟩
  split at e
  · split_ifs at e with a <;> (obtain rfl := Option.some_inj.1 e; exact ⟨rfl, rfl, a⟩)
  · cases e
theorem party_on_committee {y key : Bytes} {j : Party G}
    (e : ((s.committeeBy y).bind fun (ρ, d) => (partyOf d key).bind (partyAt ρ)) = some j) :
    ∃ x ∈ s.committees, x.1 = G.committee j ∧ x.2.2 = y := by
  obtain ⟨⟨ρ, d⟩, hr, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨n, -, e⟩ := Option.bind_eq_some_iff.1 e
  have hj := List.find?_some e
  unfold St.committeeBy at hr
  obtain ⟨x, hx, e2⟩ := Option.map_eq_some_iff.1 hr
  have h2 := List.find?_some hx
  simp only [decide_eq_true_eq] at hj h2
  exact ⟨x, List.mem_of_find?_eq_some hx, (Prod.mk.inj e2).1.trans hj.1.symm, h2⟩

theorem RunNew.batch {e : ℕ × RunOf G} (a : RunNew s h p x z e) (hk : e.2.kind = 2) : ∃ y ∈ s.stored, y.host = h ∧
    y.party = e.2.party ∧ y.committee = e.2.parts.getD 3 [] ∧ y.called = e.2.parts.getD 5 [] := by
  obtain ⟨d, new, m, y, -, -, hy, hj, e1, e2, -, -⟩ := a
  obtain ⟨q, hq, r1, r2, -⟩ := readTask_side hy
  cases new with
  | true => rw [hk] at e1; simp at e1
  | false =>
    have y2 : y.kind = 2 ∨ y.kind = 4 := by
      rw [hk, if_neg Bool.false_ne_true] at e1; split_ifs at e1 <;> omega
    unfold St.partyFor at hj
    dsimp only at hj
    rw [if_neg (by omega), if_pos ⟨by omega, Bool.false_ne_true⟩] at hj
    obtain ⟨u, hu, e3⟩ := Option.map_eq_some_iff.1 hj
    have h2 := List.find?_some hu
    simp only [decide_eq_true_eq] at h2
    rw [e2, hq]
    exact ⟨u, List.mem_of_find?_eq_some hu, h2.2.2, e3, h2.1.trans r1, h2.2.1.trans r2⟩
theorem RunNew.keygen {e : ℕ × RunOf G} (a : RunNew s h p x z e) (hk : e.2.kind = 1 ∨ e.2.kind = 4) :
    ∃ y ∈ s.committees, y.1 = G.committee e.2.party ∧ y.2.2 = e.2.storedUnder := by
  obtain ⟨d, new, m, y, -, -, hy, hj, e1, -, e3, e4, -⟩ := a
  obtain ⟨q, -, -, -, hk3⟩ := readTask_side hy
  unfold St.partyFor at hj
  dsimp only at hj
  unfold RunOf.storedUnder
  cases new with
  | true =>
    have k4 : e.2.kind = 4 := by simpa using e1
    rw [if_neg (by simp), if_neg (by simp)] at hj
    split_ifs at hj
    rw [if_neg (by omega), e4]
    exact party_on_committee hj
  | false =>
    have e1' : e.2.kind = y.kind ∧ y.kind ≠ 4 := by
      rw [if_neg Bool.false_ne_true] at e1; split_ifs at e1 <;> omega
    have k1 : y.kind = 1 := by omega
    rw [if_pos (by simp [k1])] at hj
    obtain ⟨⟨ρ, dd⟩, -, hj⟩ := Option.bind_eq_some_iff.1 hj
    dsimp only at hj
    split_ifs at hj
    rw [if_pos (e1'.1.trans k1), e3]
    exact party_on_committee hj

theorem RelaySide.ask (hs : RelaySide s) (hp : s.procs h = some p) (a : AskPost s h p x z s') : RelaySide s' := by
  obtain ⟨p', hp', -, -, hr, -⟩ := a.proc
  have mono : ∀ y ∈ s.stored, y ∈ s'.stored := by
    intro y hy
    rcases a.stored with e | ⟨_, -, -, -, _, -, -, -, e⟩ <;> rw [e]
    exacts [hy, List.mem_cons_of_mem _ hy]
  refine ⟨fun h₁ p₁ h1 e he hk => ?_, ?_, fun y hy => ?_, fun h₁ p₁ h1 e he hk => ?_⟩
  · suffices u : ∃ y ∈ s.stored, y.host = h₁ ∧ y.party = e.2.party ∧ y.committee = e.2.parts.getD 3 [] ∧
        y.called = e.2.parts.getD 5 [] from let ⟨y, hy, v⟩ := u; ⟨y, mono y hy, v⟩
    by_cases c : h₁ = h
    · subst c
      obtain rfl : p₁ = p' := Option.some_inj.1 (h1.symm.trans hp')
      rcases hr e he with ⟨e0, he0, -, u2, u3, u4, -⟩ | u | u
      · rw [u3, u4]; exact hs.batch h₁ p hp e0 he0 (u2.symm.trans hk)
      · omega
      · exact u.batch hk
    · exact hs.batch h₁ p₁ ((a.others h₁ c).symm.trans h1) e he hk
  · rcases a.stored with e | ⟨e0, -, -, hn, y, y1, -, y3, e⟩ <;> rw [e]
    · exact hs.once
    · exact List.pairwise_cons.2 ⟨fun b hb u => hn ⟨b, hb, u.2.symm.trans y3, u.1.symm.trans y1⟩, hs.once⟩
  · rw [a.committees]
    rcases a.stored with e | ⟨e0, he0, hk, -, y0, -, y2, y3, e⟩ <;> rw [e] at hy
    · exact hs.homes y hy
    · rcases List.mem_cons.1 hy with rfl | hy
      · rw [y2, y3]; exact hs.keygen h p hp e0 he0 hk
      · exact hs.homes y hy
  · rw [a.committees]
    by_cases c : h₁ = h
    · subst c
      obtain rfl : p₁ = p' := Option.some_inj.1 (h1.symm.trans hp')
      rcases hr e he with ⟨e0, he0, -, u2, u3, -, u5, -⟩ | u | u
      · rw [u3, u5]; exact hs.keygen h₁ p hp e0 he0 (u2 ▸ hk)
      · omega
      · exact u.keygen hk
    · exact hs.keygen h₁ p₁ ((a.others h₁ c).symm.trans h1) e he hk
theorem PacksKept.ask (hs : PacksKept s) (hp : s.procs h = some p) (a : AskPost s h p x z s') : PacksKept s' := by
  intro h₁ p₁ h1
  by_cases c : h₁ = h
  swap
  · obtain ⟨u1, u2⟩ := hs h₁ p₁ ((a.others h₁ c).symm.trans h1)
    exact ⟨fun e he => (u1 e he).congr a.committees, fun rd hrd => (u2 rd hrd).congr a.committees⟩
  subst c
  obtain ⟨u1, u2⟩ := hs h₁ p hp
  obtain ⟨p', hp', -, -, hr, -⟩ := a.proc
  have e1 : p₁ = p' := Option.some_inj.1 (h1.symm.trans hp')
  subst e1
  refine ⟨fun e he => RunPack.congr a.committees ?_, fun rd hrd => ReadyPack.congr a.committees ?_⟩
  · rcases hr e he with ⟨e0, he0, v⟩ | ⟨-, rd, hrd, -, -, v⟩ | ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, v⟩
    · exact v.2.2.2.2.2.2.2.2 (u1 e0 he0)
    · exact v (u2 rd hrd)
    · exact v
  · rcases a.ready _ h1 rd hrd with v | ⟨e0, he0, -, -, v⟩
    · exact u2 rd v
    · exact v (u1 e0 he0)
theorem PacksKept.committee (hs : PacksKept s) (y : ℕ × Bytes × Bytes)
    (inj : ∀ x ∈ y :: s.committees, ∀ x' ∈ y :: s.committees, x.2.2 = x'.2.2 → x = x') :
    PacksKept { s with committees := y :: s.committees } := by
  have fits : ∀ q, PackFits (G := G) s.committees q → PackFits (G := G) (y :: s.committees) q :=
    fun q ⟨a, x, hx, b⟩ => ⟨a, x, List.mem_cons_of_mem _ hx, b⟩
  have rb : ∀ {hsh : Bytes} {v}, s.committeeBy hsh = some v →
      ({ s with committees := y :: s.committees } : St G).committeeBy hsh = some v := by
    intro hsh v hv
    unfold St.committeeBy at hv ⊢
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hv
    have hx2 : x.2.2 = hsh := by simpa using List.find?_some hx
    have hxm := List.mem_of_find?_eq_some hx
    by_cases hy : y.2.2 = hsh
    · obtain rfl : y = x := inj y List.mem_cons_self x (List.mem_cons_of_mem _ hxm) (hy.trans hx2.symm)
      simp [hy]
    · simp [hy, hx]
  intro h₁ p₁ h1
  obtain ⟨u1, u2⟩ := hs h₁ p₁ h1
  refine ⟨fun e he => ?_, fun rd hrd => ?_⟩
  · obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := u1 e he
    refine ⟨a1, a2, a3, a4, fun k sl p => ?_, a6, fun sl => ⟨(a7 sl).1, fits _ (a7 sl).2⟩⟩
    obtain ⟨b1, b2⟩ := a5 k sl p
    refine ⟨b1, fun f => ?_⟩
    obtain ⟨t, ht, hk⟩ := b2 f
    refine ⟨t, ?_, hk⟩
    have ht' := Option.mem_def.1 ht
    unfold RunOf.task at ht'
    obtain ⟨v, hv, hvt⟩ := Option.map_eq_some_iff.1 ht'
    exact Option.mem_def.2 (by unfold RunOf.task; exact Option.map_eq_some_iff.2 ⟨v, rb hv, hvt⟩)
  · obtain ⟨a1, a2, a3⟩ := u2 rd hrd
    exact ⟨a1, a2, fun sl => ⟨(a3 sl).1, fits _ (a3 sl).2⟩⟩
theorem RunNew.parts {e : ℕ × RunOf G} (a : RunNew s h p x z e) : RunParts e.2 := by
  obtain ⟨d, new, m, y, -, -, hy, hj, e1, e2, e3, e4, -, e5, -⟩ := a
  unfold readTask at hy
  obtain ⟨q, hq, hy⟩ := Option.bind_eq_some_iff.1 hy
  rw [hq, Option.getD_some] at e2
  unfold RunParts
  rw [e1, e2, e3, e4, e5]
  split at hy
  swap
  · cases hy
  next b eb =>
  have byte (n : Fin 256) (u : b.val = n.val) : q.getD 1 [] = [n] := eb.trans (congrArg (fun v => [v]) (Fin.ext u))
  split at hy
  swap
  · cases hy
  obtain rfl := Option.some_inj.1 hy
  unfold St.partyFor at hj
  cases new with
  | true =>
    dsimp only at hj
    rw [if_neg (by simp), if_neg (by simp)] at hj
    have k3 : b.val = 3 := by_contra fun u => by rw [if_neg fun v => u v.1] at hj; cases hj
    exact ⟨nofun, fun _ => ⟨byte 3 k3, rfl, (if_pos k3).symm⟩⟩
  | false =>
    simp only [Bool.false_eq_true, if_false]
    refine ⟨fun u => ⟨byte 1 ?_, trivial, trivial⟩, fun u => ?_⟩ <;> split_ifs at u <;> omega
theorem PartsKept.ask (hs : PartsKept s) (hp : s.procs h = some p) (a : AskPost s h p x z s') : PartsKept s' := fun h₁ p₁ h1 e he => by
  obtain ⟨p', hp', -, -, hr, -⟩ := a.proc
  by_cases c : h₁ = h
  swap
  · exact hs h₁ p₁ ((a.others h₁ c).symm.trans h1) e he
  subst c
  obtain rfl : p₁ = p' := Option.some_inj.1 (h1.symm.trans hp')
  rcases hr e he with ⟨e0, he0, u⟩ | u | u
  · exact u.2.2.2.2.2.2.1 (hs h₁ p hp e0 he0)
  · exact ⟨fun v => by omega, fun v => by omega⟩
  · exact u.parts

def Logged.Began (e : Logged G) (y : Handle) (d : Bytes) : Prop :=
  (e.call = .start d ∨ e.call = .join d) ∧ (∃ m, e.shown = .started (some y) m) ∧ ∃ q, decodeParts d = some q
theorem spend_runs (L : Ledger G) (h p j nm new) : (L.spend h p j nm new).runs = L.runs := by
  unfold Ledger.spend; split <;> rfl
theorem step_runs_began {g : Tables} (L : Ledger G) {e : Logged G} {y d} (a : e.Began y d) :
    (Ledger.step g L e).runs = (e.host, e.proc, y, d) :: L.runs := by
  obtain ⟨a | a, ⟨m, b⟩, q, c⟩ := a <;> simp only [Ledger.step, a, b, c]
  · split_ifs <;> simp [spend_runs, Ledger.files]
  · simp [spend_runs, Ledger.files]
theorem step_runs_else {g : Tables} (L : Ledger G) {e : Logged G} (a : ¬ ∃ y d, e.Began y d) :
    (Ledger.step g L e).runs = L.runs := by
  unfold Ledger.step
  cases hc : e.call <;> simp only []
  case start d =>
    split
    · next r m q b c => exact absurd ⟨r, d, .inl hc, ⟨m, b⟩, q, c⟩ a
    · rfl
  case join d =>
    split
    · next r m q b c => exact absurd ⟨r, d, .inr hc, ⟨m, b⟩, q, c⟩ a
    · rfl
  all_goals (repeat' split) <;> rfl
theorem fold_runs_proc {g : Tables} (l : List (Logged G)) :
    ∀ y ∈ (l.reverse.foldl (Ledger.step g) {}).runs, ∃ e ∈ l, e.proc = y.2.1 := by
  induction l with
  | nil => intro y hy; simp at hy
  | cons e l ih =>
    intro y hy
    rw [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil] at hy
    by_cases a : ∃ y d, e.Began y d
    · obtain ⟨y0, d, a⟩ := a
      rw [step_runs_began _ a] at hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact ⟨e, List.mem_cons_self, rfl⟩
      · exact let ⟨e', he', u⟩ := ih y hy; ⟨e', List.mem_cons_of_mem _ he', u⟩
    · rw [step_runs_else _ a] at hy
      exact let ⟨e', he', u⟩ := ih y hy; ⟨e', List.mem_cons_of_mem _ he', u⟩

variable {P : Program G} {X : Tables} {w w' : World P X}
theorem LogSide.congr (hs : LogSide s w) (hp : s'.procs = s.procs) (hl : w'.log = w.log) (hst : w'.started = w.started) :
    LogSide s' w' := by
  have e : w'.ledger = w.ledger := by unfold World.ledger; rw [hl]
  exact ⟨by rw [hp, e, hst]; exact hs.batch, by rw [hp, e, hst]; exact hs.fresh, by rw [e]; exact hs.once⟩

theorem LogSide.ask (hs : LogSide s w) (hp : s.procs h = some p) (a : AskPost s h p x z s') (hst : w'.started = w.started)
    (hl : (z = .word false ∧ w'.log = w.log) ∨ ∃ ro dk, w'.log = ⟨h, (w.started h).1, ro, x, z, dk⟩ :: w.log) :
    LogSide s' w' := by
  obtain ⟨p', hp', hn, hle, hr, hnew⟩ := a.proc
  have hruns : (w'.ledger.runs = w.ledger.runs ∧ ∀ e, ¬ RunNew s h p x z e) ∨ ∃ y d m, (x = .start d ∨ x = .join d) ∧
      z = .started (some y) m ∧ w'.ledger.runs = (h, (w.started h).1, y, d) :: w.ledger.runs := by
    rcases hl with ⟨hz, hl⟩ | ⟨ro, dk, hl⟩
    · refine .inl ⟨by unfold World.ledger; rw [hl], ?_⟩
      rintro e ⟨_, _, _, _, -, u, -⟩
      rw [hz] at u; cases u
    · have e : w'.ledger = Ledger.step X w.ledger ⟨h, (w.started h).1, ro, x, z, dk⟩ := by
        unfold World.ledger; rw [hl, List.reverse_cons, List.foldl_append]; rfl
      by_cases b : ∃ y d, (⟨h, (w.started h).1, ro, x, z, dk⟩ : Logged G).Began y d
      · obtain ⟨y, d, b⟩ := b
        obtain ⟨m, hm⟩ := b.2.1
        exact .inr ⟨y, d, m, b.1, hm, by rw [e, step_runs_began _ b]⟩
      · refine .inl ⟨by rw [e, step_runs_else _ b], ?_⟩
        rintro e0 ⟨d, new, m, y, u1, u2, u3, -⟩
        obtain ⟨q, hq, -⟩ := readTask_side u3
        refine b ⟨_, d, ?_, ⟨m, u2⟩, q, hq⟩
        cases new
        exacts [.inl u1, .inr u1]
  have mono : ∀ y ∈ w.ledger.runs, y ∈ w'.ledger.runs := by
    intro y hy
    rcases hruns with ⟨e, -⟩ | ⟨_, _, _, -, -, e⟩ <;> rw [e]
    exacts [hy, List.mem_cons_of_mem _ hy]
  refine ⟨fun h₁ p₁ h1 e he hk => ?_, fun h₁ p₁ h1 y d hy => ?_, fun h₁ n y d d' h1 h2 => ?_⟩
  · rw [hst]
    by_cases c : h₁ = h
    · subst c
      obtain rfl : p₁ = p' := Option.some_inj.1 (h1.symm.trans hp')
      rcases hr e he with ⟨e0, he0, u1, u2, -, u4, -⟩ | u | u
      · obtain ⟨d, v1, v2⟩ := hs.batch h₁ p hp e0 he0 (by rw [← u2]; exact hk)
        exact ⟨d, by rw [hn, u1]; exact mono _ v1, by rw [u4]; exact v2⟩
      · omega
      · rcases hruns with ⟨-, v⟩ | ⟨y, d, m, v1, v2, v3⟩
        · exact absurd u (v e)
        · obtain ⟨d0, new, m0, y0, u1, u2, u3, -, -, u6, -⟩ := u
          obtain ⟨q, hq, -⟩ := readTask_side u3
          obtain rfl : d0 = d := by
            cases new <;> rcases v1 with v1 | v1 <;> rw [v1] at u1 <;> cases u1 <;> rfl
          rw [v2] at u2
          cases u2
          exact ⟨d0, by rw [v3, hn]; exact List.mem_cons_self, by rw [u6, hq]; rfl⟩
    · obtain ⟨d, v1, v2⟩ := hs.batch h₁ p₁ ((a.others h₁ c).symm.trans h1) e he hk
      exact ⟨d, mono _ v1, v2⟩
  · rw [hst] at hy
    have old : (h₁, (w.started h₁).1, y, d) ∈ w.ledger.runs → y.2 ≤ p₁.started := by
      intro hy
      by_cases c : h₁ = h
      · subst c
        obtain rfl : p₁ = p' := Option.some_inj.1 (h1.symm.trans hp')
        exact (hs.fresh h₁ p hp y d hy).trans hle
      · exact hs.fresh h₁ p₁ ((a.others h₁ c).symm.trans h1) y d hy
    rcases hruns with ⟨e, -⟩ | ⟨y0, d0, m, v1, v2, e⟩ <;> rw [e] at hy
    · exact old hy
    · rcases List.mem_cons.1 hy with u | hy
      · obtain ⟨rfl, -, rfl, -⟩ : h₁ = h ∧ _ ∧ y = y0 ∧ d = d0 := by simpa using u
        obtain rfl : p₁ = p' := Option.some_inj.1 (h1.symm.trans hp')
        have := hnew d0 y m v1 v2
        omega
      · exact old hy
  · rcases hruns with ⟨e, -⟩ | ⟨y0, d0, m, v1, v2, e⟩ <;> rw [e] at h1 h2
    · exact hs.once h₁ n y d d' h1 h2
    · have apart : ∀ d1, (h, (w.started h).1, y0, d1) ∉ w.ledger.runs := fun d1 u => by
        have := hs.fresh h p hp y0 d1 u
        have := hnew d0 y0 m v1 v2
        omega
      rcases List.mem_cons.1 h1 with u | u <;> rcases List.mem_cons.1 h2 with v | v
      · cases u; cases v; rfl
      · cases u; exact absurd v (apart _)
      · cases v; exact absurd u (apart _)
      · exact hs.once h₁ n y d d' u v

theorem LogSide.spawn (hs : LogSide s w) {p0 : Proc G} (h0 : p0.runs = []) (hp : s'.procs = update s.procs h (some p0))
    (hl : w'.log = w.log) {ro : Bytes} (hst : w'.started = update w.started h (w.made, ro))
    (hn : ∀ e ∈ w.log, e.proc < w.made) : LogSide s' w' := by
  have e : w'.ledger = w.ledger := by unfold World.ledger; rw [hl]
  refine ⟨fun h₁ p₁ h1 e0 he hk => ?_, fun h₁ p₁ h1 y d hy => ?_, by rw [e]; exact hs.once⟩
  · rw [hp] at h1
    by_cases c : h₁ = h
    · subst c; rw [update_self] at h1; cases h1; rw [h0] at he; cases he
    · rw [update_of_ne c] at h1
      rw [e, hst, update_of_ne c]; exact hs.batch h₁ p₁ h1 e0 he hk
  · rw [hp] at h1
    rw [e, hst] at hy
    by_cases c : h₁ = h
    · subst c
      rw [update_self] at hy
      obtain ⟨e1, he1, u⟩ := fold_runs_proc w.log _ hy
      exact absurd (hn e1 he1) (by rw [u]; exact lt_irrefl _)
    · rw [update_of_ne c] at h1 hy
      exact hs.fresh h₁ p₁ h1 y d hy
end Refine.MoulinMajorityFull
