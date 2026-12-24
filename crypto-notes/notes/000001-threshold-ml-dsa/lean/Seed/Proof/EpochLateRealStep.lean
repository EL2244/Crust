import Seed.Proof.EpochLateRealStart
/-! # One call in the game with the late name and under the reduction -/
noncomputable section
namespace Seed.EpochReal.Naming
open World
open Classical Finset Common Seed.Keys Seed.KeysSim Seed.Go Seed.Session Seed.Session.Real
open Session.Frame (Safe Off Near Acts)
variable {w : World} {leaf : w.Root → w.R → Option Timelock.Ek} {y : w.Seeds × w.KeysDraws} {g : w.R}
  {T₀ T₁ : Finset (w.Run × w.V)} {e l : w.State} {β : Type}

def NoChal : w.Inner → Prop | .seal (.challenge ..) | .seal (.verdict ..) => False | _ => True
theorem Plain.noChal {x : w.Inner} (h : Plain x) : NoChal x := by
  unfold NoChal
  split <;> first | exact h | trivial
theorem only_late {ok : w.Inner → Prop} (h : ∀ x, NoChal x → ok x) (x : w.Late) (s)
    (hc : s.2.join ≠ none → ∀ x, ok x) : Only ok (lateFront x s) := by
  have p : ∀ x, Plain x → ok x := fun x e => h x e.noChal
  rcases x with (x | ⟨r, u⟩ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _)) | a | u
  · exact Only.ite (fun _ => trivial) fun _ => (only_seed p (fun _ => h _ trivial) _).map _
  · exact Only.ite (fun _ => trivial) fun _ => ((only_standing r).mono p).bind fun _ => Only.ite (fun _ => trivial)
      fun _ => ⟨h _ trivial, fun _ => ((only_follow r).mono p).bind fun _ => trivial⟩
  iterate 4 exact ((only_rest (fun _ e => by cases e) (fun _ _ e => by cases e) (fun _ e => by cases e) _).mono p).map _
  · exact ⟨h _ trivial, fun _ => trivial⟩
  iterate 2 exact Only.ite (fun _ => trivial) fun c => (Only.call (hc c _)).map _
  iterate 3 exact ⟨h _ trivial, fun _ => trivial⟩
  · exact (only_seed p (fun _ => h _ trivial) _).bind fun _ => (only_seed p (fun _ => h _ trivial) _).map _
  · rcases s with ⟨⟨_ | r, n⟩, _ | _⟩ <;> try trivial
    exact ⟨h _ trivial, fun _ => Only.ite (fun _ => trivial) fun _ => ⟨h _ trivial, fun _ => trivial⟩⟩
theorem only_guess (x : w.Late) (s) : Only (fun _ => True) (guessHost g x s) := by
  rcases x with (x | ⟨r, u⟩ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _)) | a | u
  · exact Only.ite (fun _ => trivial) fun _ => (Only.call trivial).map _
  · exact Only.ite (fun _ => trivial) fun _ => (only_gather fun _ => (Only.call trivial).map _).bind fun _ =>
      Only.ite (fun _ => trivial) fun _ => (Only.call trivial).map _
  any_goals exact (Only.call trivial).map _
  any_goals exact Only.ite (fun _ => (Only.call trivial).map _) fun _ => trivial
  · exact (Only.call trivial).bind fun _ => (Only.call trivial).map _
  · trivial

variable (leaf y g)
abbrev HE := atop (leafHost leaf y) front
abbrev HR := atop (HE leaf y) (guessHost g)
abbrev HL := atop (lateHost leaf y) lateFront
abbrev Guess (w : World) := (Option w.Run × Bool × Bool) × (Option w.Run × Bool) × w.State
abbrev Named (w : World) := ((Option w.Run × Bool) × Option (Option w.R)) × w.State
/-- The view g will not be named. -/
def Dead (v : Named w) : Prop := v.1.2 ≠ some (some g) ∧
  (v.1.2 ≠ none ∨ ∃ r, v.1.1.1 = some r ∧ Off (u := fr y) (r, w.row g) (st y v.2.1).book)
/-- The tests of tails before the start, before the name and after it. -/
inductive Stage : Option w.Run → Bool → Option (Option w.R) → Finset (w.Run × w.V) → Finset (w.Run × w.V) → Prop
  | before : Stage none false none ∅ ∅ | unnamed (r) : Stage (some r) false none ∅ {(r, w.row g)}
  | named (r) : Stage (some r) true (some (some g)) {(r, w.row g)} {(r, w.row g)}
def Rel (u : Guess w) (v : Named w) : Prop := u.1.2.2 = false ∧ u.1.1 = v.1.1.1 ∧ u.2.1 = v.1.1 ∧
  ∃ T₀ T₁, Stage g v.1.1.1 u.1.2.1 v.1.2 T₀ T₁ ∧ IR y g T₀ T₁ u.2.2 v.2 ∧ (v.2.2.named = none ↔ v.1.1.1 = none) ∧
    (u.1.2.1 = true → ∀ n ∈ v.2.2.named, n.2 = g)
variable {leaf y g}

theorem guess_dead (x : w.Late) (u : Guess w) (h : u.1.2.2 = true) : (HR leaf y g x u).2.1.2.2 = true := by
  rcases x with (x | ⟨r, u⟩ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _)) | a | u
  all_goals
    simp only [atop, guessHost, exec_bind, exec_map, exec_pure]
    try split_ifs
    all_goals simp only [exec_bind, exec_map, exec_pure, h, Bool.true_or]
    try split_ifs <;> simp only [exec_map, exec_pure, h, Bool.true_or]
theorem late_keeps {St} (h : (x : w.Inner) → St → x.Reply × St) (x : w.Late) (s t) :
    (s.2 ≠ none ∨ (∀ u, x ≠ .name u) → (exec h (lateFront x s) t).1.2.2 = s.2) ∧
      (s.1.1 ≠ none → (exec h (lateFront x s) t).1.2.1.1 = s.1.1) := by
  have f := fun (x : w.Call) (e : ∀ r u, x ≠ .start r u) s t => front_run h e s t
  rcases x with (x | ⟨r, u⟩ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _)) | a | u
  rotate_right
  · rcases s with ⟨⟨_ | r, n⟩, _ | _⟩ <;> try exact ⟨fun _ => rfl, fun _ => rfl⟩
    refine ⟨fun c => c.elim (absurd rfl) fun c => absurd rfl (c u), fun _ => ?_⟩
    simp only [lateFront, exec_bind]
    split_ifs <;> simp only [exec_bind, exec_pure]
  · simp only [lateFront]
    split_ifs <;> simp only [exec_map, exec_pure, f (.seed x) (fun _ _ e => by cases e), implies_true, and_self]
  · simp only [lateFront]
    split_ifs with c
    · exact ⟨fun _ => rfl, fun _ => rfl⟩
    · refine ⟨fun _ => ?_, fun d => absurd (.inl d) c⟩
      simp only [exec_bind]
      split_ifs <;> simp only [exec_bind, exec_pure]
  rotate_right
  · simp only [lateFront, exec_bind, exec_map, fun x => f (.seed x) (fun _ _ e => by cases e), implies_true, and_self]
  all_goals
    simp only [lateFront]
    try split_ifs
    all_goals exact ⟨fun _ => by simp only [exec_map, exec_pure], fun _ => by
      first | simp only [exec_map, exec_pure]; done | rw [exec_map]; exact f _ (fun _ _ e => by cases e) _ _⟩
theorem late_dead (x : w.Late) (v : Named w) (h : Dead y g v) : Dead y g (HL leaf y x v).2 := by
  have k := late_keeps (lateHost leaf y) x v.1 v.2
  by_cases c : v.1.2 = none
  swap
  · exact ⟨(k.1 (.inl c)).symm ▸ h.1, .inl ((k.1 (.inl c)).symm ▸ c)⟩
  obtain ⟨r, hr, off⟩ := h.2.resolve_left (not_not.2 c)
  have o : ∃ r, (HL leaf y x v).2.1.1.1 = some r ∧ Off (u := fr y) (r, w.row g) (st y (HL leaf y x v).2.2.1).book :=
    ⟨r, (k.2 (by simp [hr])).trans hr, off_run (only_late (ok := fun _ => True) (fun _ _ => trivial) x _
      fun _ _ => trivial) off⟩
  refine ⟨?_, .inr o⟩
  by_cases d : ∀ u, x ≠ .name u
  · exact (k.1 (.inr d)).symm ▸ h.1
  obtain ⟨u, rfl⟩ : ∃ u, x = .name u := by simpa using d
  obtain ⟨⟨⟨_, n⟩, _⟩, t⟩ := v
  obtain rfl : _ = some r := hr
  obtain rfl : _ = none := c
  simp only [atop, lateFront, exec_bind]
  split_ifs with b <;> simp only [exec_bind, exec_pure]
  · nofun
  rintro ⟨⟩
  rw [ask, exec_call, late_seed] at b
  exact b ((test_reply _ (told t.1) (r, w.row g)).2 (.inr (by rw [off.test]; exact off.1)))

/-- A call to the session through the outer layer. -/
theorem front_seed {h : (x : w.Inner) → w.State → x.Reply × w.State}
    (hh : ∀ x σ, h (.seed x) σ = (ans y (st y σ.1) (told σ.1) x, x :: σ.1, σ.2)) {x} (b : ¬ Barred x) (s σ) :
    exec h (front (.seed x) s) σ = ((some (ans y (st y σ.1) (told σ.1) x), s),
      (exec h ((s.1.map follow).getD (pure ())) (x :: σ.1, σ.2)).2) := by
  simp only [front, if_neg b, exec_bind, ask, exec_call, hh, exec_pure]
theorem corrupt_keep {p : w.Back β} (hp : Only Plain p) (e : w.State) :
    (st y (exec (leafHost leaf y) p e).2.1).book.corrupt = (st y e.1).book.corrupt ∧
    (st y (exec (lateHost leaf y) p e).2.1).book.corrupt = (st y e.1).book.corrupt := by
  have : ∀ (x : w.SeedCall) σ, Plain (.seed x) → (nxt y σ x).book.corrupt = σ.book.corrupt := fun x σ hx => by
    by_cases b : Booked x
    · unfold Booked at b
      split at b <;> first | exact hx.elim | exact b.elim | skip
      rw [nxt_game (by exact id)]
      simp only [Call.to, step, Session.Frame.Book.step]
      split_ifs <;> rfl
    · rw [(nxt_free (a := ∅) (b := ∅) b).2]
  constructor <;> refine exec_inv (I := fun s : w.State => (st y s.1).book.corrupt = (st y e.1).book.corrupt)
    (fun x s o r => ?_) hp rfl
  all_goals
    obtain ⟨xl, ⟨n, K, H⟩⟩ := s
    rcases x with x | _ | x | _ | _ | _
    · exact (congrArg (fun s : Seen y => s.book.corrupt) (st_cons x xl)).trans ((this x _ o).trans r)
    all_goals first | exact r | exact o.elim | cases n <;> cases x <;> exact r
theorem after_run {s : Option w.Run} (h : IR y g T₀ T₁ e l) :
    IR y g T₀ T₁ (exec (leafHost leaf y) ((s.map follow).getD (pure ())) e).2
      (exec (lateHost leaf y) ((s.map follow).getD (pure ())) l).2 ∧
    (exec (lateHost leaf y) ((s.map follow).getD (pure ())) l).2.2.named = l.2.named :=
  ⟨(plain_run (only_after s) h).2, named_run ((only_after s).mono fun _ => Plain.noBegin) l⟩
theorem Stage.off {r b v q} (h : Stage g r b v ∅ T₁) (hq : q ∈ T₁) :
    b = false ∧ v = none ∧ ∃ s, r = some s ∧ q = (s, w.row g) := by
  generalize e : (∅ : Finset (w.Run × w.V)) = T at h
  cases h
  · simp at hq
  · exact ⟨rfl, rfl, _, rfl, mem_singleton.1 hq⟩
  · exact absurd e.symm (by simp)
theorem Stage.free {r v} (h : Stage g r false v T₀ T₁) : T₀ = ∅ ∧ ∀ s ∈ r, (s, w.row g) ∈ T₁ := by
  cases h <;> simp
theorem rel_step (hr : w.row.Injective) (x : w.Late) (u : Guess w) (v : Named w) (h : Rel y g u v) :
    ((HR leaf y g x u).2.1.2.2 = true ∧ Dead y g (HL leaf y x v).2) ∨
      ((HR leaf y g x u).1 = (HL leaf y x v).1 ∧ Rel y g (HR leaf y g x u).2 (HL leaf y x v).2) := by
  obtain ⟨⟨_, nm, _⟩, _, e⟩ := u
  obtain ⟨⟨⟨r, n⟩, vl⟩, l⟩ := v
  obtain ⟨e1, e2, e3, T₀, T₁, sg, ir, hn, hg⟩ := h
  dsimp only at e1 e2 e3 sg ir hn hg
  subst e1 e3
  obtain rfl := e2.symm
  have rest : ∀ x : w.Call, Only Plain (front x (r, n)) → (∀ r u, x ≠ .start r u) →
      let a := exec (leafHost leaf y) (front x (r, n)) e; let b := exec (lateHost leaf y) (front x (r, n)) l
      a.1.1 = b.1.1 ∧ Rel y g ((r, nm, false), a.1.2, a.2) ((b.1.2, vl), b.2) := fun x o ns => by
    have p := plain_run (leaf := leaf) o ir
    have f := front_run (lateHost leaf y) ns (r, n) l
    have m := named_run (leaf := leaf) (y := y) (o.mono fun _ => Plain.noBegin) l
    exact ⟨congrArg (·.1) p.1, rfl, f.symm, congrArg (·.2) p.1, T₀, T₁, f.symm ▸ sg, p.2, by rw [m, f]; exact hn,
      by rw [m]; exact hg⟩
  have same : Rel y g ((r, nm, false), (r, n), e) (((r, n), vl), l) := ⟨rfl, rfl, rfl, T₀, T₁, sg, ir, hn, hg⟩
  have chal : ∀ x : Timelock.Call w.Lb w.C, nm = true →
      (leafHost leaf y (.seal x) e).1 = (lateHost leaf y (.seal x) l).1 ∧
      Rel y g ((r, nm, false), (r, n), (leafHost leaf y (.seal x) e).2)
        (((r, n), vl), (lateHost leaf y (.seal x) l).2) :=
    fun x c => by
      obtain ⟨a, b1, b2, b3, b4, b5, b6⟩ := ir
      obtain ⟨xe, Ke⟩ := e
      obtain ⟨xl, ⟨N, K, H⟩⟩ := l
      have eq : ∀ H, re g ⟨N, K, H⟩ = ⟨N, K, H⟩ := fun H => by
        rcases N with _ | ⟨θ, u⟩
        · rfl
        · obtain rfl : u = g := hg c _ rfl
          rfl
      obtain rfl : Ke = _ := b6.trans (eq H)
      exact ⟨rfl, rfl, rfl, rfl, T₀, T₁, sg, ⟨a, b1, b2, b3, b4, b5, (eq _).symm⟩, hn, hg⟩
  have gate : vl.join = none ↔ nm = false := by cases sg <;> simp
  rcases x with (x | ⟨s, u⟩ | _ | _ | _ | _ | (_ | _ | _ | _ | _ | _)) | a | u
  · simp only [atop, guessHost, lateFront]
    split_ifs with c
    · exact .inr ⟨rfl, same⟩
    simp only [exec_map, early, exec_call, atop]
    by_cases b : Barred x
    · simp only [front, if_pos b, exec_pure]
      refine .inr ⟨trivial, ?_⟩
      rw [decide_eq_false fun ⟨_, _, d⟩ => by unfold Refused at d; split at d <;> first | exact b | exact d]
      simpa using same
    rw [front_seed early_seed b, front_seed late_seed b]
    rcases seed_step x b (fun _ _ d => c (d ▸ trivial)) ir with ⟨d1, d2, d3⟩ | ⟨rfl, q, d1, d2, d3⟩
    · have := after_run (leaf := leaf) (s := r) d2
      refine .inr ⟨congrArg some d1, ?_, rfl, rfl, T₀, T₁, sg, this.1, this.2.symm ▸ hn, this.2.symm ▸ hg⟩
      cases nm
      · exact decide_eq_false fun ⟨s, hs, d⟩ => (d3 sg.free.1).1 _ (sg.free.2 s hs) d
      · rfl
    · obtain ⟨rfl, rfl, s, rfl, rfl⟩ := sg.off d1
      refine .inl ⟨decide_eq_true ⟨s, rfl, d3.resolve_right fun ⟨_, d, _⟩ => c (d ▸ trivial)⟩, nofun,
        .inr ⟨s, rfl, off_run (only_after _) d2⟩⟩
  · simp only [atop, guessHost, lateFront]
    split_ifs with c
    · exact .inr ⟨rfl, same⟩
    obtain rfl : r = none := by_contra fun d => c (.inl d)
    cases sg
    have g1 := exec_gather (h := HE leaf y) (J := fun t => t.1 = (none, n) ∧ Idle y e t.2)
      (v := fun j => ((stand y l s j).getD default).2.2.2) (k := fun j => (fun a : Option (Option (Bool × Bool × Bool ×
        Bool)) => (a.join.map (·.2.2.2)).getD false) <$> early (.seed (onGame (.standing s j)))) (fun j t ht => by
        obtain ⟨_, t⟩ := t
        obtain ⟨rfl, ht⟩ := ht
        simp only [exec_map, early, exec_call, atop, front_seed early_seed (x := onGame (.standing s j)) id]
        refine ⟨?_, trivial, (idle_stand ht s j).2⟩
        rw [← ir.stand, ← (idle_stand ht s j).1, stand]
        cases ans y (st y t.1) (told t.1) (onGame (.standing s j)) <;> rfl) (parties s) false (s := ((none, n), e))
      ⟨rfl, rfl, rfl, rfl⟩
    have g2 := run_standing (y := y) (h := lateHost leaf y) late_seed s l
    have g3 : {j ∈ parties s | (fun j => if j ∈ parties s then ((stand y l s j).getD default).2.2.2 else false) j} =
        holders y l s := filter_congr fun j hj => by simp only [hj, if_true]
    simp only [exec_bind, g1.1, g3]
    rw [g2.1]
    generalize (exec (HE leaf y) _ _).2 = t at g1 ⊢
    obtain ⟨_, t⟩ := t
    obtain ⟨-, rfl, g1⟩ := g1
    have ir := ir.idle g1 g2.2
    have hh : holders y (exec (lateHost leaf y) (standing s) l).2 s = holders y l s :=
      filter_congr fun j _ => by rw [(idle_stand g2.2 s j).1]
    have nn : (exec (lateHost leaf y) (standing s) l).2.2.named = none := g2.2.2.2 ▸ hn.2 rfl
    rw [← hh]
    generalize (exec (lateHost leaf y) (standing s) l).2 = l at ir nn ⊢
    split_ifs with c2
    · exact .inr ⟨rfl, rfl, rfl, rfl, _, _, .before, ir, by simp [nn], nofun⟩
    simp only [exec_map, early, exec_call, atop, exec_bind, ask, exec_pure]
    rcases start_live (leaf := leaf) (n := n) (u := u) hr ir nn c c2 with ⟨d1, d2⟩ | ⟨d1, d2⟩
    · refine .inr ⟨trivial, by simp only [d1]; rfl, rfl, congrArg (·.2) d1, _, _, .unnamed s, d2, ?_, nofun⟩
      rw [named_run ((only_follow s).mono fun _ => Plain.noBegin)]
      simp [lateHost, nn, leafHost, host, KeysOpen.serve]
    · exact .inl ⟨by simp only [d1]; rfl, nofun, .inr ⟨s, rfl, off_run (only_follow s) (off_step _ _ d2)⟩⟩
  iterate 4
    · simp only [atop, guessHost, lateFront, exec_map, early, exec_call]
      refine .inr ⟨?_, (rest _ (only_rest ?_ ?_ ?_ _) ?_).2⟩
      · first | trivial | refine (rest _ (only_rest ?_ ?_ ?_ _) ?_).1 <;> intros <;> exact fun e => by cases e
      all_goals intros; exact fun e => by cases e
  · exact .inr (rest (.seal .start) ⟨trivial, fun _ => trivial⟩ fun _ _ e => by cases e)
  iterate 2
    · simp only [atop, guessHost, lateFront, gate]
      cases nm
      · exact .inr ⟨rfl, same⟩
      · exact .inr (chal _ rfl)
  iterate 3 exact .inr (rest (.seal _) ⟨trivial, fun _ => trivial⟩ fun _ _ e => by cases e)
  · simp only [atop, guessHost, lateFront, exec_map, exec_bind, early, exec_call,
      front_seed early_seed (x := onGame (.corrupt a)) id, front_seed late_seed (x := onGame (.corrupt a)) id,
      front_seed early_seed (x := .longTerm a) id, front_seed late_seed (x := .longTerm a) id]
    rcases seed_step (onGame (.corrupt a)) id nofun ir with ⟨-, d2, d3⟩ | ⟨rfl, q, d1, d2, d3⟩
    · have p1 := after_run (leaf := leaf) (s := r) d2
      have p2 := plain_step (leaf := leaf) (.seed (.longTerm a)) _ _ trivial p1.1
      rw [early_seed, late_seed] at p2
      have p3 := after_run (leaf := leaf) (s := r) p2.2
      refine .inr ⟨congrArg some p2.1, ?_, rfl, rfl, T₀, T₁, sg, p3.1, (p3.2.trans p1.2).symm ▸ hn,
        (p3.2.trans p1.2).symm ▸ hg⟩
      cases nm
      · refine decide_eq_false ?_
        have q := p2.1
        dsimp only at q
        rw [q, ans, if_pos ((corrupt_keep (only_after r) _).2.symm ▸ (d3 sg.free.1).2 a rfl)]
        nofun
      · rfl
    · obtain ⟨rfl, rfl, s, rfl, rfl⟩ := sg.off d1
      obtain ⟨_, ⟨⟩, d3⟩ := d3.resolve_left id
      refine .inl ⟨decide_eq_true ?_, nofun, .inr ⟨s, rfl, off_run (only_after _) ?_⟩⟩
      · rw [ans, if_neg ((corrupt_keep (only_after _) _).1.symm ▸ d3)]
        rfl
      · exact off_step (leaf := leaf) (.seed (.longTerm a)) _ (off_run (only_after _) d2)
  · cases sg with
    | before => exact .inr ⟨rfl, same⟩
    | named r => exact .inr ⟨rfl, same⟩
    | unnamed r =>
      simp only [atop, guessHost, lateFront, exec_bind, exec_pure, ask, exec_call, late_seed]
      by_cases c : u = g
      · subst c
        have := name_live (leaf := leaf) ir (fun d => by simpa using hn.1 d)
        rw [if_neg this.1]
        refine .inr ⟨rfl, by simp, rfl, rfl, _, _, .named r, this.2.1, by simpa using this.2.2.2, fun _ m hm => ?_⟩
        have e := congrArg (·.named) this.2.2.1
        simp only [re, exec_bind, exec_call, exec_pure] at e hm
        rw [show _ = some m from hm] at e
        exact (congrArg (·.2) (Option.some.inj e)).symm
      · refine .inl ⟨by simp [c], ?_⟩
        split_ifs <;> simp [Dead, c]
end Seed.EpochReal.Naming
