import Gyre.Records.Proof.ConcealStep
import Gyre.Records.Proof.ConcealLog
/-! # Shifting hidden keys: one move of game 1 -/
noncomputable section
namespace Gyre.Records
open Common Gyre.Circuit Classical Function
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Suite Note Ext header Coins gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask Bounded luck rowsOf dealt program slice)
open Gyre.Keyed (Key closed Digest Long spread start inlay coupled_on coupled_of_map coupled_all coupled_then)
open scoped ENNReal
variable {p : Setup} {π : Primitives} {α β : Type} {δ : Shift p π} {z : Seeds p.N π} {keys : ℕ → Party p → Key} {ω : Coins p}
  {enc : Text p π → Bytes} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat}

def Mem.Revealed (m : Mem p π) (n : ℕ) (l : Party p) : Prop :=
  ∃ x ∈ m.state.procs[n]?, x.members.isSome ∧ (l ∈ p.C ∩ x.job.com.members ∨ n ∈ m.opened)
def Shift.Live (δ : Shift p π) (m : Mem p π) : Prop :=
  (∀ n l, m.Revealed n l → δ.dk n l = 0) ∧ ∀ sid i l, m.Shown sid i l → δ.dh sid i l = 0 ∧ δ.dt sid i l = 0
def Shift.Ok (δ : Shift p π) : Prop := (∀ sid i l, i ∈ p.C ∨ l ∈ p.C → δ.dh sid i l = 0) ∧ ∀ sid i l, i ∈ p.C → δ.dt sid i l = 0
def Shift.mem (δ : Shift p π) (m : Mem p π) : Mem p π := { m with state := δ.state m.state }

theorem proc_fields (x : Proc p π) : (δ.proc x).party = x.party ∧ (δ.proc x).job = x.job ∧ (δ.proc x).members = x.members := by
  unfold Shift.proc; cases h : x.members <;> simp [Shift.at, h]
theorem shown_shift (m : Mem p π) (sid i l) : (δ.mem m).Shown sid i l ↔ m.Shown sid i l := by
  constructor
  · rintro ⟨⟨n, x⟩, h, c⟩
    obtain ⟨a, b, d⟩ := State.dealer_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 (List.getElem?_map.symm.trans b)
    simp only [proc_fields] at d
    exact ⟨(n, y), State.dealer_iff.2 ⟨a, hy, d⟩, c⟩
  · rintro ⟨⟨n, x⟩, h, c⟩
    obtain ⟨a, b, d⟩ := State.dealer_iff.1 h
    exact ⟨(n, δ.proc x), State.dealer_iff.2 ⟨a, List.getElem?_map.trans (by rw [b]; rfl), by simpa only [proc_fields] using d⟩, c⟩
theorem note_shift (m : Mem p π) (x L) : (δ.mem m).note x L = m.note x L := by
  rcases x with x | x
  · have a : (δ.mem m).Opens x = m.Opens x := by cases x <;> simp only [Mem.Opens, shown_shift]
    have b : (δ.mem m).First x = m.First x := by cases x <;> simp only [Mem.First, shown_shift]
    simp only [Mem.note, a, b]
  · rfl
theorem Shift.Live.D {m : Mem p π} (h : δ.Live m) {sid i l} (s : m.Shown sid i l) : δ.D sid i l = 0 := by
  obtain ⟨⟨n, x⟩, a, c⟩ := s
  obtain ⟨a, b, -, j, d⟩ := State.dealer_iff.1 a
  unfold Shift.D
  split
  · rfl
  · rw [a]; exact h.1 n l ⟨x, b, by cases e : x.members <;> simp_all, j ▸ c⟩
theorem noted_shift (s : State p π) (g mv) : noted Γ H E (δ.state s) g mv = noted Γ H E s g mv := by
  cases mv <;> try rfl
  rename_i n
  simp only [noted, Shift.state, List.getElem?_map]
  cases s.procs[n]? with
  | none => rfl
  | some x => simp only [Option.map_some, Shift.proc]; cases x.members <;> rfl
/-- A program whose calls the shift leaves in place. -/
theorem still (c : Tabs p π α) (h : Path (fun y => moved δ z y = y ∧ ∀ T, back δ z T y = T y) (fun _ _ => True) (fun _ => True) c)
    (T : Tab₂ p π) : Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = back δ z r'.2) 1 0 (lawWith (ro law₂) c (back δ z T)) (lawWith (ro law₂) c T) := by
  induction c generalizing T with
  | ret a => exact Coupled.pure ⟨rfl, rfl⟩
  | draw l k ih => simpa [lawWith] using (Coupled.refl l).bind fun b _ e => e ▸ ih b (h b) T
  | ask y k ih =>
    have : (ro law₂ y T).map (fun r => (r.1, back δ z r.2)) = ro law₂ y (back δ z T) := by
      cases h0 : T y with
      | some v => rw [ro_some _ h0, ro_some _ ((h.1.2 T).trans h0), PMF.pure_map]
      | none =>
        rw [ro_none _ h0, ro_none _ ((h.1.2 T).trans h0), PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun w => ?_))
        have a := Adds.update h0 v
        dsimp only [comp]
        by_cases hw : w = y
        · subst hw; rw [h.1.2, a.here]; simp
        · rw [back_congr δ z (a.off _ fun e => hw (moved_inj δ z (e.trans h.1.1.symm)))]; simp [hw]
    simpa [lawWith] using (coupled_of_map (Rel := fun r r' => r = (r'.1, back δ z r'.2)) _ this fun _ _ => rfl).bind
      fun _ r' e => e ▸ ih r'.1 (h.2 _ trivial) r'.2
theorem read_shift {m : Mem p π} (h : δ.Live m) (x : In p π) (T : Tab₂ p π) :
    Coupled (fun r r' => r.1 = r'.1 ∧ r.2 = back δ z r'.2) 1 0 (lawWith (ro law₂) (look 1 z keys False m x) (back δ z T))
      (lawWith (ro law₂) (look 1 (δ.seeds z) (δ.drawn keys) False (δ.mem m) x) T) := by
  have pb (x : In p π) : Path (fun y => moved δ z y = y ∧ ∀ T, back δ z T y = T y) (fun _ _ => True) (fun _ => True) (pub x) :=
    ⟨⟨rfl, fun _ => rfl⟩, fun _ _ => trivial⟩
  have dr {sid i l} (s : m.Shown sid i l) : drawn (δ.drawn keys) sid i l = drawn keys sid i l := by simp [drawn_shift, h.D s]
  have hf {sid i l} (s : m.Shown sid i l) (k) : Path (fun y => moved δ z y = y ∧ ∀ T, back δ z T y = T y) (fun _ _ => True)
      (fun _ => True) (priv (.half k sid i l)) :=
    ⟨⟨by simp [moved, h.D s], fun T => by simp only [back]; rw [h.D s, (h.2 _ _ _ s).1, add_zero]; simp⟩, fun _ _ => trivial⟩
  have ht {sid i l} (s : m.Shown sid i l) (k) : Path (fun y => moved δ z y = y ∧ ∀ T, back δ z T y = T y) (fun _ _ => True)
      (fun _ => True) (priv (.tagKey k sid i l)) :=
    ⟨⟨by simp [moved, h.D s], fun T => by simp only [back]; rw [h.D s, (h.2 _ _ _ s).2, add_zero]; simp⟩, fun _ _ => trivial⟩
  suffices e : look 1 (δ.seeds z) (δ.drawn keys) False (δ.mem m) x = look 1 z keys False m x ∧ Path (fun y => moved δ z y = y ∧
      ∀ T, back δ z T y = T y) (fun _ _ => True) (fun _ => True) (look 1 z keys False m x) by rw [e.1]; exact still _ e.2 T
  cases x with
  | mask => simpa [look] using pb _
  | give => simpa [look] using pb _
  | deal => exact ⟨rfl, pb _⟩
  | coin => exact ⟨rfl, pb _⟩
  | pad k sid V G v i l =>
    by_cases s : m.Shown sid i l ∧ m.Shown sid l i
    · simp only [look, shown_shift, dr s.1, dr s.2, s, true_and, and_self, or_true, if_true]
      split
      · exact pb _
      split
      · refine (hf s.1 _).bind fun _ _ => (hf s.2 _).bind fun _ _ => ?_
        split
        · exact ⟨⟨by simp [moved, (h.2 _ _ _ s.1).1, (h.2 _ _ _ s.2).1], fun T => by
            simp only [back]; rw [(h.2 _ _ _ s.1).1, (h.2 _ _ _ s.2).1, add_zero, add_zero]⟩, fun _ _ => trivial⟩
        · exact pb _
      · exact pb _
    · have e (z keys) (m' : Mem p π) (s : ¬ (m'.Shown sid i l ∧ m'.Shown sid l i)) :
          look 1 z keys False m' (.pad k sid V G v i l) = pub _ := by
        simp only [look, false_or, show (1 : Stage) ≠ 0 by decide, s, if_false]
        split; rfl; split <;> rfl
      rw [e _ _ _ s, e _ _ _ (by simpa only [shown_shift] using s)]
      exact ⟨rfl, pb _⟩
  | tag k sid i l y =>
    by_cases s : m.Shown sid i l
    · simp only [look, shown_shift, dr s, s, or_true, if_true, true_and]
      split
      · refine (ht s _).bind fun _ _ => ?_
        split
        · exact ⟨⟨rfl, fun _ => rfl⟩, fun _ _ => trivial⟩
        · exact pb _
      · exact pb _
    · have e (z keys) (m' : Mem p π) (s : ¬ m'.Shown sid i l) : look 1 z keys False m' (.tag k sid i l y) = pub _ := by
        simp only [look, false_or, show (1 : Stage) ≠ 0 by decide, s, if_false]
        split <;> rfl
      rw [e _ _ _ s, e _ _ _ (by simpa only [shown_shift] using s)]
      exact ⟨rfl, pb _⟩
  | kappa k sid i l | stream k sid i l | half k sid i l | tagKey k sid i l =>
    by_cases s : m.Shown sid i l
    · simp only [look, shown_shift, dr s, s, or_true, and_true, show (1 : Stage) ≠ 3 by decide, if_false, true_and, id_map]
      split
      · first | exact hf s _ | exact ht s _ | exact ⟨⟨by simp [moved, h.D s], fun T => by simp only [back]; rw [h.D s, add_zero]⟩, fun _ _ => trivial⟩
      · exact pb _
    · simpa [look, shown_shift, s] using pb _
theorem inside_sim {m m' : Mem p π} {T' : Tab₂ p π} {P} {c : Code p π α} {c' : Code p π β} {Q}
    (h : Sim₂ δ z keys m m' P c c' Q) (b : m'.book = m.book) (hP : P (m.book, back δ z T')) :
    Coupled (fun r r' => Q r.1.1 r'.1.1 ∧ r.1.2 = r'.1.2 ∧ r.2 = back δ z r'.2 ∨ Broken δ z r.1.2 r'.1.2) 1 0
      (lawWith (ro law₂) (inside 1 z keys m c) (back δ z T')) (lawWith (ro law₂) (inside 1 (δ.seeds z) (δ.drawn keys) m' c') T') := by
  rw [lawWith_inside, lawWith_inside]
  exact Coupled.map (h _ _ ⟨b.symm, rfl⟩ hP)
theorem Sound.out {u : Mem p π × Tab₂ p π} (s : Sound z keys enc u) (sid) (i) (hi : i ∉ p.C) (y) (hy : y ∈ u.1.state.dealer sid i) (l) :
    drawn keys sid i l = some (y.2.out l) := by
  obtain ⟨n, x⟩ := y
  obtain ⟨a, b, -, -, d⟩ := State.dealer_iff.1 hy
  simp [drawn, hi, a, (s.1.procs n x b).small, s.2 n x b (by cases e : x.members <;> simp_all)]
theorem Sound.fit {u : Mem p π × Tab₂ p π} (s : Sound z keys enc u) (ok : δ.Ok)
    (h : δ.Live u.1) (n : ℕ) : ∀ x ∈ u.1.state.procs[n]?, ∀ M ∈ x.members,
      Fit δ z keys (x.job, M.1) x ∧ ∀ l ∈ p.C, (x.own.bind (·.wires l)).isSome → δ.D (x.job, M.1) x.party l = 0 := fun x hx M hM => by
  have f := s.1.procs _ x hx
  obtain ⟨a, k, hk, w⟩ := f.dealt M hM
  have d : (n, x) ∈ u.1.state.dealer (x.job, M.1) x.party := State.dealer_iff.2 ⟨a, hx, rfl, rfl, by simp [show _ = _ from hM]⟩
  refine ⟨⟨f.honest, s.out _ _ f.honest _ d, fun i k hk => (Classical.em (i ∈ p.C)).imp_right fun hi => ?_, f.script, f.objected, ok.1 _, ok.2 _,
    s.1.apart, s.1.key f.slot⟩, fun l hl c => h.D ⟨_, d, .inl (Finset.mem_inter.2 ⟨hl, (f.listed M hM).1 l ((w l).1.2 ?_).1⟩)⟩⟩
  swap
  · rwa [show x.own = some k from hk] at c
  obtain ⟨y, a, rfl⟩ := f.keys M hM i hi k hk
  exact s.out _ _ hi y a _
theorem Sound.slots {u : Mem p π × Tab₂ p π} (s : Sound z keys enc u) : Sim₂.Slots z u.1.state.seeds := ⟨s.1.apart, fun _ _ => s.1.key⟩
/-- Dealing after the check of the list. -/
def dealTail (z : Seeds p.N π) (keys : ℕ → Party p → Key) (ω : Coins p) (enc : Text p π → Bytes) (n : ℕ) (x : Proc p π) (M : Members p)
    (e : Party p → π.kem.EK) (c : Party p → Key) (m : Mem p π) (r : Option (Party p → Option (Bool × π.kem.CT × Key)) × Book p.N π) :
    Tabs p π (Sent p π × Mem p π) := r.1.elim (pure ({}, { m with book := r.2 })) fun links =>
  sample (unif (Party p → Rows p Fq)) >>= fun u => inside 1 z keys (dealtAt ω m n x M r.2 u) (dealRest enc x M e links c (keys n)) >>= fun y =>
    pure (y.1.1, { dealtAt ω m n x M r.2 u with book := y.2, state := { m.state with procs := m.state.procs.set n y.1.2 } })
theorem dealAt_tail (n) (x : Proc p π) (M e a b) (m : Mem p π) : dealAt 1 z keys ω enc n x M e a b m = sample (unif (Party p → Key)) >>= fun c =>
    inside 1 z keys m (checkList enc m.state.seeds n x M e a b c) >>= dealTail z keys ω enc n x M e c m := dealAt_eq ..
theorem tail_met {z' z'' n x M e c m r T} (h : δ.Met z z' (Prod.snd r)) :
    ∀ y ∈ (lawWith (ro law₂) (dealTail z'' keys ω enc n x M e c m r) T).support, δ.Met z z' y.1.2.book := fun y hy => by
  obtain ⟨_ | l, bk⟩ := r
  · cases mem_lawWith_pure.1 hy; exact h
  · obtain ⟨v, -, hy⟩ := mem_lawWith_seq.1 hy
    obtain ⟨w, hw, hy⟩ := mem_lawWith_seq.1 hy
    cases mem_lawWith_pure.1 hy
    exact met_stays δ z (ρ := readerAt z'' keys 1 _) _ (by exact h) _ (runs_inside hw)
/-- One move of game 1, on the keys as they are and on shifted keys. -/
theorem move_shift (inj : Injective enc) (ok : δ.Ok) (x) {m : Mem p π} {T : Tab₂ p π}
    (s : Sound z keys enc (m, back δ z T)) (h : δ.Live m) :
    Coupled (fun r r' => ¬ δ.Live r.2.1 ∨ Broken δ z r.2.1.book r'.2.1.book ∨
      (r.1 = r'.1 ∧ r'.2.1 = δ.mem r.2.1 ∧ r.2.2 = back δ z r'.2.2)) 1 0
      (hostAt z keys ω enc Γ H E 1 x (m, back δ z T)) (hostAt (δ.seeds z) (δ.drawn keys) ω enc Γ H E 1 x (δ.mem m, T)) := by
  refine Coupled.map ?_
  have g : ∀ n : ℕ, (δ.mem m).state.procs[n]? = (m.state.procs[n]?).map δ.proc := fun _ => List.getElem?_map
  rcases x with x | mv
  · simp only [host, lawWith_map]
    exact Coupled.map ((read_shift h x T).mono (fun _ _ r => .inr (.inr ⟨r.1, rfl, r.2⟩)) le_rfl le_rfl)
  rcases kind_cases mv m.state with hk | ⟨n, M, e, a, b, x, rfl, hx⟩
  · rw [host_plain 1 _ hk, host_plain 1 _ (hk.imp_right fun h => by rw [g, h]; rfl), lawWith_map, lawWith_map, strict_one, strict_one,
      show noted Γ H E (δ.mem m).state (δ.mem m).gifts mv = noted Γ H E m.state m.gifts mv from noted_shift ..]
    have c := coupled_on (inside_sim (m := { m with gifts := noted Γ H E m.state m.gifts mv })
      (m' := { δ.mem m with gifts := noted Γ H E m.state m.gifts mv }) (T' := T)
      (Sim₂.drive (Γ := Γ) (H := H) (E := E) (s := m.state) hk (s.fit ok h _) s.slots s.out) rfl s.1.cast)
    refine Coupled.map (c.mono ?_ le_rfl le_rfl)
    · rintro r r' ⟨⟨⟨q | ⟨⟨t, x, hx, M, hM, l, d⟩, k, -⟩, q'⟩, b, c⟩ | k, hs⟩
      · exact .inr (.inr ⟨q.symm, by simp only [Shift.mem, q, q', b], c⟩)
      swap
      · exact .inr (.inl k)
      · have f := s.1.procs _ x hx
        obtain ⟨y, hy, -, -, -, -, e⟩ := (drive_runs inj s.1.cast hk (runs_inside hs)).2.1.procs _ x hx
        refine .inl fun lv => d ?_
        have := lv.1 mv.proc l ⟨y, hy, by simp [(e (by simp [show _ = _ from hM])).1, show _ = _ from hM], .inr (by simp [t, k])⟩
        simp [Shift.D, f.honest, (f.dealt M hM).1, this]
  · have f := s.1.procs _ x hx
    have ad (c) : checkList enc (δ.mem m).state.seeds n (δ.proc x) M e a b c = checkList enc m.state.seeds n x M e a b c := by
      unfold Shift.proc; cases x.members <;> rfl
    simp only [host, Move.proc, hx, g, Option.map_some, dealAt_tail, ad]
    rw [lawWith_sample_seq, lawWith_sample_seq]
    refine coupled_then (Coupled.refl _) ?_
    rintro co _ rfl
    rw [lawWith_seq, lawWith_seq]
    refine coupled_then (coupled_on (inside_sim (m := m) (m' := δ.mem m) (P := fun _ => True) (Sim₂.checkList s.slots) rfl trivial)) ?_
    rintro ⟨⟨o, bk⟩, T₁⟩ ⟨⟨o', bk'⟩, T₂⟩ ⟨⟨⟨q, pl⟩, q', q''⟩ | k, hs⟩
    swap
    · exact coupled_all fun y hy y' hy' => .inr (.inl (k.imp (fun k => tail_met k y' hy') fun k => tail_met k y hy))
    dsimp only at q q' q'' pl ⊢
    subst q q' q''
    rcases o with _ | links
    · exact Coupled.pure (.inr (.inr ⟨rfl, rfl, rfl⟩))
    have r1 := runs_inside hs
    obtain ⟨a1, a2, a3⟩ := admit_runs s.1.cast hx r1
    have g1 := s.1.cast.quiet (.checkList ..) r1
    have px : δ.proc x = x := by simp [Shift.proc, a1]
    have kn : δ.drawn keys n = fun l => keys n l + δ.D (x.job, M) x.party l := funext fun l => by simp [Shift.drawn, Shift.D, f.honest, a2]
    simp only [dealTail, Option.map_some, Option.elim, px, kn]
    rw [lawWith_sample_seq, lawWith_sample_seq]
    refine coupled_then (Coupled.refl _) ?_
    rintro u _ rfl
    rw [lawWith_seq, lawWith_seq]
    by_cases hC : ∀ l ∈ p.C ∩ x.job.com.members, δ.D (x.job, M) x.party l = 0
    · have c := coupled_on (inside_sim (δ := δ) (z := z) (keys := keys) (m := dealtAt ω m n x M bk u) (m' := dealtAt ω (δ.mem m) n x M bk u) (T' := T₂) (P := fun _ => True)
        (Sim₂.rest (enc := enc) (x := x) (M := M) (e := e) (co := co) (k := keys n) (fun l => by simp [drawn, f.honest, a2, f.small])
          (f.idle a1).2.2.2 hC a3 (pl links rfl)) rfl trivial)
      refine coupled_then c ?_
      · rintro ⟨⟨⟨o, y⟩, bk⟩, T₃⟩ ⟨⟨⟨o', y'⟩, bk'⟩, T₄⟩ ⟨⟨⟨q₀, q⟩, q', q''⟩ | k, hs⟩
        swap
        · exact Coupled.pure (.inr (.inl k))
        dsimp only at q₀ q q' q'' ⊢
        subst q₀ q q' q''
        have r2 := runs_inside hs
        have j : y.job = x.job := r2.leaves (rest_job ..)
        refine Coupled.pure (.inr (.inr ⟨rfl, ?_, rfl⟩))
        simp only [Shift.mem]
        rw [Shift.set (rest_runs inj g1.cast hx a1 a2 a3 r2).2.2.2 j]
        rfl
    · push Not at hC
      obtain ⟨l, hl, d⟩ := hC
      refine coupled_all fun r hr _ _ => .inl fun lv => d ?_
      obtain ⟨w, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
      cases mem_lawWith_pure.1 hr
      have := lv.1 n l ⟨_, List.getElem?_set_self (List.getElem?_eq_some_iff.1 hx).1,
        by rw [(rest_runs inj g1.cast hx a1 a2 a3 (runs_inside hw)).2.2.2]; rfl,
        .inl (by rw [(runs_inside hw).leaves (rest_job ..)]; exact hl)⟩
      simp [Shift.D, f.honest, a2, this]
end Gyre.Records
