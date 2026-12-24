import Freshet.Dealing.Witness.Coordinator.Base
import Freshet.Dealing.Witness.Coordinator.Algebra
/-! # The preparation under fixed values of the oracles

The values that honest dealers deal, as functions of the oracles' values `g`, and the run of `prepare` phase by phase. -/
noncomputable section
namespace Freshet.Dealing.Witness.Coordinator
open Common ShortLived Classical Finset Function

variable {G : Setting} (g : Oracles G) (a : Rho × Mat) (κ : Fin G.U) {b₀ : State G}
/-! ## What honest dealers deal -/
def coinsAt (i : Party G) : Coins G := g (.coins κ i)
def lotOp (i : Party G) (b : Lot G) : Pair × Op :=
  (G.shape b (g (.draw (κ, i, b) ((coinsAt g κ i).seed b).1)).1, (g (.draw (κ, i, b) ((coinsAt g κ i).seed b).1)).2)
def commitAt (i : Party G) (b : Lot G) : Dig × RangeKeys.Cover G.toSetting := g (.commit (κ, i, b) (lotOp g κ i b).2)
def sealedAt (i : Party G) (b : Lot G) : Dig × RangeKeys.Cover G.toSetting :=
  ((commitAt g κ i b).1, RangeKeys.content (G := G.toSetting) a.2 b (lotOp g κ i b).1 + (commitAt g κ i b).2)
def listedAt (i : Party G) (b : Lot G) : Op :=
  if b.val < G.ks then 0 else (lotOp g κ i b).2 + g (.list κ i (coinsAt g κ i).master.1 b)
def holdAt (i l : Party G) : Holding G :=
  ⟨fun b => poly ((coinsAt g κ i).seed b).1 ((coinsAt g κ i).seed b).2 l,
    fun b => if b.val < G.ks then poly (lotOp g κ i b).2 ((coinsAt g κ i).opCoef b) l else 0,
    poly (coinsAt g κ i).master.1 (coinsAt g κ i).master.2 l, fun v k => Locks.evalRow ((coinsAt g κ i).rows v k) (G.x l),
    fun b => Packed.share (modq (lotOp g κ i b).1.1) ((coinsAt g κ i).extra b) l, []⟩
def rootsAt (i l : Party G) : Dig := g (.root κ i l (g (.salt κ i l)) (holdAt g κ i l) ((coinsAt g κ i).maskAt l))
def hdAt (i : Party G) : Dig :=
  g (.header κ i (fun b => (sealedAt g a κ i b).1) (fun b => (sealedAt g a κ i b).2) (listedAt g κ i, []) (rootsAt g κ i))
def wAt (i : Party G) : Weights G := g (.weights κ i (hdAt g a κ i))
def scAt (i : Party G) : Scores G := fun j => (holdAt g κ i j).scores (wAt g a κ i) ((coinsAt g κ i).maskAt j)
def outAt (i : Party G) : DealOut G :=
  ⟨hdAt g a κ i, fun b => (sealedAt g a κ i b).1, fun b => (sealedAt g a κ i b).2, listedAt g κ i, rootsAt g κ i,
    fun j => if j ∈ G.C then some (holdAt g κ i j) else none,
    fun j => if j ∈ G.C then some ((coinsAt g κ i).maskAt j) else none, scAt g a κ i⟩
/-- The replies to the requests to deal. -/
def outs (l : Party G) : Option (DealOut G) := if l ∈ G.C then none else some (outAt g a κ l)
/-- What party `l` takes from dealer `i`. -/
def gotAt (l i : Party G) : Option ((Dig × Scores G) × (Lot G → Dig) × Holding G × Bool) :=
  if i ∈ G.C then none else some ((hdAt g a κ i, scAt g a κ i), fun b => (sealedAt g a κ i b).1, holdAt g κ i l, true)

theorem fixed_sealedAt (i : Party G) (b : Lot G) :
    fixed g (sealed a.2 κ i (coinsAt g κ i) b) = .pure (sealedAt g a κ i b) := rfl
theorem fixed_listedAt (i : Party G) (b : Lot G) : fixed g (listed κ i (coinsAt g κ i) b) = .pure (listedAt g κ i b) := by
  unfold listed listedAt; split <;> rfl
theorem fixed_holdAt (i l : Party G) : fixed g (holding κ i (coinsAt g κ i) l) = .pure (holdAt g κ i l) :=
  fixed_then (fixed_each (v := lotOp g κ i) fun _ => rfl) _
theorem fixed_rootsAt (i l : Party G) :
    fixed g (rootOf κ i (holdAt g κ i l) l ((coinsAt g κ i).maskAt l)) = .pure (rootsAt g κ i l) := rfl

theorem deal_at {s : State G} {l : Party G} (hd : ¬ s.dealt κ l) : fixed g (act s κ l a .deal) =
    .pure (some (outAt g a κ l), { s with dealt := update s.dealt κ (update (s.dealt κ) l True) }) := by
  simp only [act, if_neg hd]
  rw [fixed_then (show fixed g (read (.coins κ l)) = .pure (coinsAt g κ l) from rfl),
    fixed_then (fixed_each fun b => fixed_sealedAt g a κ l b), fixed_then (fixed_each fun b => fixed_listedAt g κ l b),
    fixed_then (fixed_each fun j => fixed_holdAt g κ l j), fixed_then (fixed_each fun j => fixed_rootsAt g κ l j)]
  rfl
theorem take_at (hG : G.Valid) {s : State G} {l i : Party G} (hi : i ∉ G.C) (hd : s.dealt κ i)
    (hg : (s.proc κ l).got i = none) : fixed g (act s κ l a (.take i)) =
      .pure (some (), s.put κ l { s.proc κ l with got := update (s.proc κ l).got i (gotAt g a κ l i) }) := by
  have e : gotAt g a κ l i = some ((hdAt g a κ i, scAt g a κ i), fun b => (sealedAt g a κ i b).1, holdAt g κ i l,
      decide (Passes (wAt g a κ i) (fun j => (holdAt g κ i j).scores (wAt g a κ i) ((coinsAt g κ i).maskAt j))
        (holdAt g κ i l) ((coinsAt g κ i).maskAt l) l)) := by
    rw [decide_eq_true (honestPasses G hG (wAt g a κ i) (coinsAt g κ i) (holdAt g κ i) ⟨lotOp g κ i, fun j => rfl⟩ l)]
    simp only [gotAt, if_neg hi]
  rw [e]
  simp only [act]; rw [if_pos ⟨hi, hd, hg⟩]
  rw [fixed_then (show fixed g (read (.coins κ i)) = .pure (coinsAt g κ i) from rfl),
    fixed_then (fixed_each fun b => fixed_sealedAt g a κ i b), fixed_then (fixed_each fun b => fixed_listedAt g κ i b),
    fixed_then (fixed_each fun j => fixed_holdAt g κ i j), fixed_then (fixed_each fun j => fixed_rootsAt g κ i j)]
  rfl

/-! ## The plan, the keys and the table -/
variable (π₀ : Plan G) (entries : Entries G)
def planAt : Plan G := fill π₀ (outs g a κ)
def keyAt (k : Fin G.K) : Vec 6 Fq :=
  (planAt g a κ π₀).sum k - ∑ i, (commitAt g κ (π₀.place (.inl k) i).1 (π₀.place (.inl k) i).2).2.1
def tabAt : Dig :=
  g (.g (.table (List.ofFn (g (.tab κ (planAt g a κ π₀) (keyAt g a κ π₀))) ++ []) (G.ents κ entries)))
/-- The processes: with the first `m` dealers taken, after the echoes, with the first `m` keys, and after the table. -/
def P1 (m : ℕ) (l : Party G) : Process G := { Process.empty with got := fun i => if i.val < m then gotAt g a κ l i else none }
def P2 (l : Party G) : Process G := { Process.empty with got := gotAt g a κ l, deal := some (planAt g a κ π₀).deal }
def P3 (l : Party G) : Process G := { P2 g a κ π₀ l with plan := some (planAt g a κ π₀) }
def P4 (m : ℕ) (l : Party G) : Process G :=
  { P3 g a κ π₀ l with keys := fun k => if k.val < m then some (keyAt g a κ π₀ k) else none }
def P5 (l : Party G) : Process G :=
  { P3 g a κ π₀ l with keys := fun k => some (keyAt g a κ π₀ k), table := some (tabAt g a κ π₀ entries, entries) }
/-- The shares of the openings that party `l` sends. -/
def sharesAt (l : Party G) : Fin G.K → Fin G.D → Op := fun k i =>
  if (π₀.place (.inl k) i).1 ∈ G.C then 0
  else ((gotAt g a κ l (π₀.place (.inl k) i).1).map fun t => t.2.2.1.op (π₀.place (.inl k) i).2).getD 0

variable {π₀}
theorem Outline.honest (ho : Outline π₀) (w : Fin G.K ⊕ Fin G.V) (i : Fin G.D) : (π₀.place w i).1 ∉ G.C := by
  rw [← mem_compl, ← ho.2.2]
  cases w with
  | inl k => obtain ⟨m, hm⟩ := ho.1.2 k i; show π₀.Kd k i ∈ _; rw [← hm]; exact ho.1.1 m
  | inr v => exact ho.1.1 _

theorem update_lt {n : ℕ} {β : Type} (f : Fin n → Option β) (i : Fin n) :
    update (fun j : Fin n => if j.val < i.val then f j else none) i (f i) = fun j => if j.val < i.val + 1 then f j else none := by
  funext j
  by_cases ej : j = i
  · subst ej; simp
  · have : j.val ≠ i.val := fun e' => ej (Fin.ext e')
    rw [update_of_ne ej]
    by_cases e' : j.val < i.val
    · rw [if_pos e', if_pos (by omega)]
    · rw [if_neg e', if_neg (by omega)]
theorem P1_succ (i l : Party G) :
    P1 g a κ (i + 1) l = { P1 g a κ i l with got := update (P1 g a κ i l).got i (gotAt g a κ l i) } :=
  congrArg (fun x => ({ Process.empty with got := x } : Process G)) (update_lt (gotAt g a κ l) i).symm
theorem P4_succ (k : Fin G.K) (l : Party G) : P4 g a κ π₀ (k + 1) l =
    { P4 g a κ π₀ k l with keys := update (P4 g a κ π₀ k l).keys k (some (keyAt g a κ π₀ k)) } :=
  congrArg (fun x => ({ P3 g a κ π₀ l with keys := x } : Process G)) (update_lt (fun k => some (keyAt g a κ π₀ k)) k).symm

theorem deal_phase (h₀ : At κ (fun _ => False) (fun _ => .empty) b₀ b₀) :
    ∃ s, Leads g a (askAll κ .deal) b₀ (outs g a κ) s ∧ At κ (· ∉ G.C) (fun _ => .empty) s b₀ := by
  obtain ⟨s, h₁, h₂⟩ := Leads.each (g := g) (a := a) (n := G.N) (f := fun l => call (Move.ask κ l .deal))
    (v := outs g a κ) (fun m s => At κ (fun j => j.val < m ∧ j ∉ G.C) (fun _ => .empty) s b₀)
    (fun l s hs => by
      by_cases hl : l ∈ G.C
      · refine ⟨s, (Leads.ask_corrupt hl).congr (if_pos hl).symm, 
          ⟨hs.dealt.trans (funext fun j => propext ?_), hs.proc, hs.other, hs.away⟩, hs.quiet⟩
        refine and_congr_left fun hj => ?_
        have : j.val ≠ l.val := fun e => hj (Fin.ext e ▸ hl)
        omega
      · refine ⟨_, (Leads.ask hl (deal_at g a κ (by rw [hs.dealt]; simp))).congr (if_neg hl).symm,
          ⟨?_, hs.proc, hs.other, fun κ' e => (update_of_ne e _ _).trans (hs.away κ' e)⟩, hs.quiet⟩
        show update s.dealt κ (update (s.dealt κ) l True) κ = _
        rw [update_self, hs.dealt]; funext j
        by_cases e : j = l
        · subst e; simp [hl]
        · have : j.val ≠ l.val := fun e' => e (Fin.ext e')
          rw [update_of_ne e]; exact propext (and_congr_left fun _ => by omega))
    (s := b₀) ⟨⟨h₀.dealt.trans (funext fun _ => by simp), h₀.proc, h₀.other, h₀.away⟩, h₀.quiet⟩
  exact ⟨s, h₁, ⟨h₂.dealt.trans (funext fun j => by simp), h₂.proc, h₂.other, h₂.away⟩, h₂.quiet⟩
theorem take_phase (hG : G.Valid) {s : State G} (hs : At κ (· ∉ G.C) (fun _ => .empty) s b₀) :
    ∃ s', Leads g a (each G.N fun i => tellAll κ (.take i)) s (fun _ => ()) s' ∧ At κ (· ∉ G.C) (P1 g a κ G.N) s' b₀ :=
  Leads.each (fun m s => At κ (· ∉ G.C) (P1 g a κ m) s b₀) (fun i s hs =>
    sweep' (fun _ => if i ∈ G.C then none else some ()) (fun l _ Q s hs _ e => by
      by_cases hi : i ∈ G.C
      · have : P1 g a κ (i + 1) l = s.proc κ l := by
          have e0 : gotAt g a κ l i = (P1 g a κ i l).got i := by simp [gotAt, P1, hi]
          rw [e, P1_succ, e0, update_eq_self]
        rw [this, put_same, if_pos hi]
        simp only [act]; rw [if_neg fun c => c.1 hi]; rfl
      · rw [take_at g a κ hG hi (by rw [hs.dealt]; exact hi) (by rw [e]; simp [P1]), if_neg hi, e]
        rw [P1_succ]) hs)
    (hs.congr fun l _ => by simp [P1, Process.empty])
theorem P1_got (l : Party G) : (P1 g a κ G.N l).got = gotAt g a κ l := funext fun i => if_pos i.isLt
theorem echoDeal_phase (ho : Outline π₀) {s : State G} (hs : At κ (· ∉ G.C) (P1 g a κ G.N) s b₀) :
    ∃ s', Leads g a (tellAll κ (.echoDeal (planAt g a κ π₀).deal)) s () s' ∧ At κ (· ∉ G.C) (P2 g a κ π₀) s' b₀ :=
  sweep' (fun _ => some ()) (fun l _ Q s _ _ e => by
    simp only [act]
    rw [if_pos ⟨by rw [e]; rfl, ho.2.1, fun i hi => ⟨holdAt g κ i l, by
      have hi' : i ∉ G.C := by rw [← mem_compl, ← ho.2.2]; exact hi
      rw [e, P1_got]; simp [gotAt, planAt, fill, outs, outAt, hi']⟩⟩, e]
    have : ({ P1 g a κ G.N l with deal := some (planAt g a κ π₀).deal } : Process G) = P2 g a κ π₀ l := by
      unfold P2; rw [← P1_got]; rfl
    rw [← this]; rfl) hs
theorem echoPlan_phase (ho : Outline π₀) {s : State G} (hs : At κ (· ∉ G.C) (P2 g a κ π₀) s b₀) :
    ∃ s', Leads g a (tellAll κ (.echoPlan (planAt g a κ π₀))) s () s' ∧ At κ (· ∉ G.C) (P3 g a κ π₀) s' b₀ :=
  sweep' (fun _ => some ()) (fun l hl Q s hs hQ e => by
    simp only [act]
    rw [if_pos ⟨by rw [e]; rfl, hs.holdsDeal (fun j _ => by rcases hQ j with h | h <;> rw [h] <;> rfl) hl, ho.1⟩, e]
    rfl) hs
theorem openKeys_phase {s : State G} (hs : At κ (· ∉ G.C) (P3 g a κ π₀) s b₀) :
    ∃ s', Leads g a (askAll κ .openKeys) s (fun l => if l ∈ G.C then none else some (sharesAt g a κ π₀ l)) s' ∧
      At κ (· ∉ G.C) (P3 g a κ π₀) s' b₀ :=
  sweep (x := .openKeys) (P' := P3 g a κ π₀) (fun l => some (sharesAt g a κ π₀ l)) (fun l hl Q s hs hQ e => by
    have hp : (s.proc κ l).plan = some (planAt g a κ π₀) := by rw [e]; rfl
    rw [← e, put_same]
    simp only [act, hp]
    rw [if_pos (hs.holdsPlan (fun j _ => by rcases hQ j with h | h <;> rw [h] <;> rfl) hl), e]
    rfl) hs
/-- The interpolated openings are those of the key lots. -/
theorem ops_eq (hG : G.Valid) (ho : Outline π₀) (k : Fin G.K) (i : Fin G.D) :
    through (fun l => (((if l ∈ G.C then none else some (sharesAt g a κ π₀ l) : Option (Fin G.K → Fin G.D → Op))).map
      fun x => x k i).getD 0) 0 = (lotOp g κ (π₀.place (.inl k) i).1 (π₀.place (.inl k) i).2).2 := by
  have hb : (π₀.place (.inl k) i).2.val < G.ks := (ho.2.1.2 _).1 k
  refine (through_congr (fun l hl => ?_) 0).trans
    (through_poly hG _ ((coinsAt g κ (π₀.place (.inl k) i).1).opCoef (π₀.place (.inl k) i).2))
  simp [hl, sharesAt, gotAt, holdAt, ho.honest, hb]
theorem key_phase (ho : Outline π₀) {ops : Fin G.K → Fin G.D → Op}
    (hops : ∀ k i, ops k i = (lotOp g κ (π₀.place (.inl k) i).1 (π₀.place (.inl k) i).2).2) {s : State G}
    (hs : At κ (· ∉ G.C) (P3 g a κ π₀) s b₀) :
    ∃ s', Leads g a (each G.K fun k => tellAll κ (.key k (ops k))) s (fun _ => ()) s' ∧
      At κ (· ∉ G.C) (P4 g a κ π₀ G.K) s' b₀ :=
  Leads.each (fun m s => At κ (· ∉ G.C) (P4 g a κ π₀ m) s b₀) (fun k s hs =>
    sweep' (fun _ => some ()) (fun l hl Q s hs hQ e => by
      have hp : (s.proc κ l).plan = some (planAt g a κ π₀) := by rw [e]; rfl
      simp only [act, hp]
      rw [if_pos ⟨hs.holdsPlan (fun j _ => by rcases hQ j with h | h <;> rw [h] <;> rfl) hl, by rw [e]; simp [P4]⟩,
        fixed_then (fixed_each (v := fun i => commitAt g κ (π₀.place (.inl k) i).1 (π₀.place (.inl k) i).2) fun i => by
          rw [hops]; rfl),
        if_pos fun i => by
          show _ = ((outs g a κ (π₀.place (.inl k) i).1).map fun x => x.cm).getD 0 (π₀.place (.inl k) i).2
          rw [outs, if_neg (ho.honest _ i)]; rfl, e]
      rw [P4_succ]; rfl) hs)
    (hs.congr fun l _ => by simp [P4, P3, P2, Process.empty])
theorem P4_keys (l : Party G) : (P4 g a κ π₀ G.K l).keys = fun k => some (keyAt g a κ π₀ k) := funext fun k => if_pos k.isLt
theorem table_phase (he : π₀.Entries entries) {s : State G} (hs : At κ (· ∉ G.C) (P4 g a κ π₀ G.K) s b₀) :
    ∃ s', Leads g a (tellAll κ (.table entries [])) s () s' ∧ At κ (· ∉ G.C) (P5 g a κ π₀ entries) s' b₀ :=
  sweep' (fun _ => some ()) (fun l hl Q s hs hQ e => by
    have hp : (s.proc κ l).plan = some (planAt g a κ π₀) := by rw [e]; rfl
    have hk : (s.proc κ l).keys = fun k => some (keyAt g a κ π₀ k) := by rw [e, P4_keys]
    simp only [act, hp]
    rw [if_pos ⟨hs.holdsPlan (fun j _ => by rcases hQ j with h | h <;> rw [h] <;> rfl) hl, fun k => by rw [hk]; simp,
      by rw [e]; rfl, he⟩, hk, e]
    rfl) hs

/-- **The preparation** leads to one plan, one vector for each key and one table at all honest parties. -/
theorem prepare_from (hG : G.Valid) (ho : Outline π₀) (he : π₀.Entries entries)
    (h₀ : At κ (fun _ => False) (fun _ => .empty) b₀ b₀) :
    ∃ s, Leads g a (prepare κ π₀ entries) b₀ (keyAt g a κ π₀, tabAt g a κ π₀ entries) s ∧
      At κ (· ∉ G.C) (P5 g a κ π₀ entries) s b₀ := by
  obtain ⟨s1, r1, h1⟩ := deal_phase g a κ h₀
  obtain ⟨s2, r2, h2⟩ := take_phase g a κ hG h1
  obtain ⟨s3, r3, h3⟩ := echoDeal_phase g a κ ho h2
  obtain ⟨s4, r4, h4⟩ := echoPlan_phase g a κ ho h3
  obtain ⟨s5, r5, h5⟩ := openKeys_phase g a κ h4
  obtain ⟨s6, r6, h6⟩ := key_phase g a κ ho (ops_eq g a κ hG ho) h5
  obtain ⟨s7, r7, h7⟩ := table_phase g a κ entries he h6
  refine ⟨s7, ?_, h7⟩
  unfold prepare
  refine r1.bind (r2.bind (r3.bind (r4.bind (r5.bind (r6.bind (r7.bind ?_))))))
  refine (Leads.each_same (v := fun k i => (commitAt g κ (π₀.place (.inl k) i).1 (π₀.place (.inl k) i).2).2.1) fun k =>
    Leads.each_same fun i => ((Leads.oracle _ rfl).map _).congr ?_).bind ?_
  · exact congrArg (fun op => (g (.commit (κ, π₀.place (.inl k) i) op)).2.1) (ops_eq g a κ hG ho k i)
  · exact (Leads.oracle _ rfl).bind ((Leads.oracle _ rfl).bind (Leads.pure _))
/-- The same from the empty state. -/
theorem prepare_leads (hG : G.Valid) (ho : Outline π₀) (he : π₀.Entries entries) :
    ∃ s, Leads g a (prepare κ π₀ entries) .empty (keyAt g a κ π₀, tabAt g a κ π₀ entries) s ∧
      At κ (· ∉ G.C) (P5 g a κ π₀ entries) s := prepare_from g a κ entries hG ho he at_empty
end Freshet.Dealing.Witness.Coordinator
